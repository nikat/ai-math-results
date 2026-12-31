import MSSC.FlowRoute
import MSSC.WalkResetLoop

/-! Initialize the walk. Save the first record address and the table
length across the reset pass, then use the length to compute both
scaled input pointers. -/
namespace MSSC.RAM.Flow.Walk
open Refine

private def save : Cmd :=
  .seq (.op (.add 6 5 2)) (.op (.add 10 4 2))

private def seedWalk : Cmd :=
  .seq (.op (.literal 7 3))
  (.seq (.op (.literal 4 130))
  (.seq (.op (.mul 4 4 10))
        (.op (.add 5 4 10))))

def reset : Cmd := .seq seed (.seq save (.seq resetLoop seedWalk))

variable {n β k H W : Nat} {f g : Table n} {m : Mem}

private theorem save_eval (h : Scatter.Header m (2^n) (recordAddr n 0))
    (last : Addr H W (recordAddr n (2^n))) :
    ∃ t, Eval H W save m t 2 ∧ Scatter.Header t (2^n) (recordAddr n 0) ∧
      t 6 = ↑(recordAddr n 0) ∧ t 10 = ↑(2^n : Nat) ∧
      ∀ j, j ≠ 6 → j ≠ 10 → t j = m j := by
  have room : 64+6*2^n ≤ recordAddr n (2^n) := by unfold recordAddr; omega
  have a₂ : Addr H W 2 := last.down (by omega)
  have a₄ : Addr H W 4 := last.down (by omega)
  have a₅ : Addr H W 5 := last.down (by omega)
  have a₆ : Addr H W 6 := last.down (by omega)
  have a₁₀ : Addr H W 10 := last.down (by omega)
  have start : Addr H W (recordAddr n 0) := last.down (by unfold recordAddr; omega)
  have size : Addr H W (2^n) := last.down (by omega)
  let s := write m 6 (recordAddr n 0)
  have first := Eval.binary .add (m:=m) a₆ a₅ a₂ start.data
    (by simp [Bin.apply,h.cursor,h.zero])
  have second := Eval.binary .add (m:=s) a₁₀ a₄ a₂ size.data
    (by simp [Bin.apply,s,write,h.count,h.zero])
  have same (j : Nat) (a : j ≠ 6) (b : j ≠ 10) : write s 10 (2^n : Nat) j = m j := by
    simp [s,write,a,b]
  refine ⟨_,first.seq second,?_,by simp [s,write],write_same ..,same⟩
  exact ⟨(same 2 (by decide) (by decide)).trans h.zero,
    (same 3 (by decide) (by decide)).trans h.one,
    (same 4 (by decide) (by decide)).trans h.count,
    (same 5 (by decide) (by decide)).trans h.cursor⟩

private theorem seedWalk_eval (len : m 10 = ↑(2^n : Nat))
    (last : Addr H W (Scale.start n+2*2^n)) :
    ∃ t, Eval H W seedWalk m t 4 ∧ t 4 = ↑(Scale.start n) ∧
      t 5 = ↑(Scale.start n+2^n : Nat) ∧ t 7 = 3 ∧
      ∀ j, j ≠ 4 → j ≠ 5 → j ≠ 7 → t j = m j := by
  have room : 130 ≤ Scale.start n := by
    have := Nat.two_pow_pos n
    unfold Scale.start Pack.base
    omega
  have a₄ : Addr H W 4 := last.down (by omega)
  have a₅ : Addr H W 5 := last.down (by omega)
  have a₇ : Addr H W 7 := last.down (by omega)
  have a₁₀ : Addr H W 10 := last.down (by omega)
  have left : Addr H W (Scale.start n) := last.down (by omega)
  have right : Addr H W (Scale.start n+2^n) := last.down (by omega)
  let s₁ := write m 7 3
  let s₂ := write s₁ 4 130
  let s₃ := write s₂ 4 (Scale.start n)
  have e₁ : Eval H W (.op (.literal 7 3)) m s₁ 1 :=
    .op (.literal a₇ (last.down (j:=3) (by omega)).data)
  have e₂ : Eval H W (.op (.literal 4 130)) s₁ s₂ 1 :=
    .op (.literal a₄ (last.down (j:=130) (by omega)).data)
  have e₃ := Eval.binary .mul (m:=s₂) a₄ a₄ a₁₀ left.data (by
    simp [s₂,s₁,write,Bin.apply,len,Scale.start,Pack.base]
    omega)
  have e₄ := Eval.binary .add (m:=s₃) a₅ a₄ a₁₀ right.data (by
    simp [s₃,s₂,s₁,write,Bin.apply,len])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq e₄)),by simp [s₃,write],write_same ..,?_,?_⟩
  · simp [s₃,s₂,s₁,write]
  · intro j a b c
    simp [s₃,s₂,s₁,write,a,b,c]

private theorem scaled_reset {t : Mem} (cur : Scale.Scaled β k f g m)
    (same : ∀ j, j < 2 ∨ j = 8 ∨ j = 9 ∨ Pack.base n ≤ j → t j = m j)
    (minima : ∀ i : Index n, t (recordAddr n i.val) = m (recordAddr n i.val)) :
    Scale.Scaled β k f g t := by
  refine ⟨⟨cur.arrays.frame ?_,(same 8 (by omega)).trans cur.left,
    (same 9 (by omega)).trans cur.level,?_⟩,?_,?_⟩
  · intro j hj
    unfold Copy.Protected at hj
    exact same j (by omega)
  · intro i
    change MinimumOn _ _ (t (recordAddr n i.val))
    rw [minima i]
    exact cur.minima i
  · intro i
    exact (same _ (by unfold Scale.start; omega)).trans (cur.lword i)
  · intro i
    exact (same _ (by unfold Scale.start; omega)).trans (cur.rword i)

theorem reset_eval (cur : Scale.Scaled β k f g m)
    (high : 256*2^n ≤ H) (bits : n+4*β+14 ≤ W) :
    ∃ u l, l ≤ 4*n+50+15*2^n ∧ Eval H W reset m u l ∧ Scale.Scaled β k f g u ∧
      u 2 = 0 ∧ u 3 = 1 ∧ u 4 = ↑(Scale.start n) ∧ u 5 = ↑(Scale.start n+2^n : Nat) ∧
      u 6 = ↑(recordAddr n 0) ∧ u 7 = 3 ∧
      (∀ i : Index n, u (recordAddr n i.val+1) = 0 ∧ u (recordAddr n i.val+2) = 0) := by
  have width : n+10 ≤ W := by omega
  have last := end_addr n high width
  have room := Pack.base_room n
  have far : 64 ≤ recordAddr n 0 := by unfold recordAddr; omega
  have pos (i : Nat) : recordAddr n 0+3*i = recordAddr n i := by unfold recordAddr; omega
  have endpos : recordAddr n 0+3*2^n ≤ Pack.base n := by rw [pos]; unfold recordAddr; omega
  obtain ⟨s,l,le,init,z,o,L,dst,_,_,keep⟩ := seed_eval cur.arrays.size high width
  obtain ⟨v,backup,h,start,len,fixed⟩ := save_eval (m:=s) ⟨z,o,L,dst⟩ last
  obtain ⟨t,scan,cells,out⟩ := resetLoop_eval h far (by rw [pos]; exact last)
  have size : t 10 = ↑(2^n : Nat) := (out 10 (by omega) (by omega) (by omega)).trans len
  obtain ⟨u,prep,a,b,c,same⟩ := seedWalk_eval size (Scale.last_addr n high width)
  have low (j : Nat) (hj : j < 4 ∨ j = 6) : u j = v j :=
    (same j (by omega) (by omega) (by omega)).trans (out j (by omega) (by omega) (by omega))
  have tape (i : Index n) : u (recordAddr n i.val) = m (recordAddr n i.val) ∧
      u (recordAddr n i.val+1) = 0 ∧ u (recordAddr n i.val+2) = 0 := by
    have big : 64 ≤ recordAddr n i.val := by unfold recordAddr; omega
    have r := cells i.val i.isLt
    rw [pos] at r
    have eq (j : Nat) (hj : 64 ≤ j) : u j = t j := same j (by omega) (by omega) (by omega)
    rw [eq _ big,eq _ (by omega),eq _ (by omega),r.1,
      fixed _ (by omega) (by omega),keep _ (by omega)]
    exact ⟨rfl,r.2⟩
  refine ⟨_,_,by omega,init.seq (backup.seq (scan.seq prep)),?_,
    (low 2 (by omega)).trans h.zero,(low 3 (by omega)).trans h.one,
    a,b,(low 6 (by omega)).trans start,c,fun i => (tape i).2⟩
  apply scaled_reset cur _ (fun i => (tape i).1)
  intro j hj
  rw [same _ (by omega) (by omega) (by omega),out _ (by omega) (by omega) (by omega),
    fixed _ (by omega) (by omega),keep _ (by omega)]

end MSSC.RAM.Flow.Walk
