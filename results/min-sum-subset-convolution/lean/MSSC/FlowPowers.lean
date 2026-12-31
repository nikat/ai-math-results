import MSSC.FlowCurrent

/-!
Produce the shift and the current positive divisor by repeated doubling.
An exponent of zero leaves the accumulator equal to one. Both loops use
register 4 for the remaining doublings and register 7 for the power.
-/
namespace MSSC.RAM.Flow.Scale

private def double : Cmd := .seq (.op (.add 7 7 7)) (.op (.sub 4 4 3))

def compute (src dst : Nat) : Cmd :=
  .seq (.op (.add 4 src 2))
  (.seq (.op (.literal 7 1))
  (.seq (.loop 4 2 double) (.op (.add dst 7 2))))

def powers : Cmd :=
  .seq (.op (.literal 2 0))
  (.seq (.op (.literal 3 1))
  (.seq (compute 1 11) (compute 8 12)))

variable {β H W : Nat} {m : Mem}

private theorem power_data (bits : β+4 ≤ W) {e : Nat} (le : e ≤ β) :
    Data W ((2:Int)^e) := by
  have val : ((2:Int)^e).natAbs ≤ 2^e := by rw [Int.natAbs_pow]; exact Nat.le_refl _
  exact Nat.le_trans (Kron.width_of_pow val) (by omega)

private theorem count_data (bits : β+4 ≤ W) {e : Nat} (le : e ≤ β) :
    Data W (e : Int) := by
  unfold Data
  rw [Int.natAbs_natCast]
  have := Nat.log2_le_self e
  omega

private theorem loop_eval {r a : Nat} (z : m 2 = 0) (o : m 3 = 1)
    (cnt : m 4 = r) (acc : m 7 = (2:Int)^a) (reg : Addr H W 12)
    (bits : β+4 ≤ W) (bound : a+r ≤ β) :
    ∃ t, Eval H W (.loop 4 2 double) m t (4*r+1) ∧ t 7 = (2:Int)^(a+r) ∧
      ∀ j, j ≠ 4 → j ≠ 7 → t j = m j := by
  have r₂ : Addr H W 2 := reg.down (by decide)
  have r₃ : Addr H W 3 := reg.down (by decide)
  have r₄ : Addr H W 4 := reg.down (by decide)
  have r₇ : Addr H W 7 := reg.down (by decide)
  induction r generalizing a m with
  | zero => exact ⟨m,.done r₄ (by omega),acc,fun _ _ _ => rfl⟩
  | succ r ih =>
    let u := write m 7 ((2:Int)^(a+1))
    let v := write u 4 r
    have add := Eval.binary .add (m:=m) r₇ r₇ r₇ (power_data bits (show a+1 ≤ β by omega))
      (by simp only [Bin.apply,acc,Int.pow_succ]; omega)
    have dec := Eval.binary .sub (m:=u) r₄ r₄ r₃ (count_data bits (show r ≤ β by omega))
      (by simp [Bin.apply,u,write,cnt,o])
    have vz : v 2 = 0 := by simp [v,u,write,z]
    obtain ⟨t,ev,out,keep⟩ := ih (a:=a+1) vz (by simp [v,u,write,o]) (by simp [v])
      (by simp [v,u,write]) (by omega)
    refine ⟨t,?_,?_,?_⟩
    · rw [show 4*(r+1)+1 = 1+2+1+(4*r+1) by omega]
      exact .again r₄ (by omega) (add.seq dec) r₂ (Int.le_of_eq vz) ev
    · rw [out,show a+1+r = a+(r+1) by omega]
    · intro j h₄ h₇
      rw [keep j h₄ h₇]
      simp [v,u,write,h₄,h₇]

theorem compute_eval {src dst e : Nat} (z : m 2 = 0) (o : m 3 = 1)
    (input : m src = e) (reg : Addr H W 12) (bits : β+4 ≤ W) (bound : e ≤ β)
    (rs : Addr H W src) (rd : Addr H W dst) :
    ∃ t, Eval H W (compute src dst) m t (4*e+4) ∧ t dst = (2:Int)^e ∧
      ∀ j, j ≠ 4 → j ≠ 7 → j ≠ dst → t j = m j := by
  have r₂ : Addr H W 2 := reg.down (by decide)
  have r₄ : Addr H W 4 := reg.down (by decide)
  have r₇ : Addr H W 7 := reg.down (by decide)
  let u := write m 4 e
  let v := write u 7 1
  have copy := Eval.binary .add (m:=m) r₄ rs r₂ (count_data bits bound)
    (by simp [Bin.apply,input,z])
  have one : Eval H W (.op (.literal 7 1)) u v 1 :=
    .op (.literal r₇ (reg.down (j:=1) (by decide)).data)
  have vz : v 2 = 0 := by simp [v,u,write,z]
  obtain ⟨s,ev,out,keep⟩ := loop_eval (r:=e) (a:=0) vz (by simp [v,u,write,o])
    (by simp [v,u,write]) (by simp [v]) reg bits (by omega)
  have save := Eval.binary .add (m:=s) rd r₇ r₂ (power_data bits bound)
    (by simp [Bin.apply,out,keep 2 (by decide) (by decide),vz])
  rw [show 4*e+4 = 1+(1+(4*e+1+1)) by omega]
  refine ⟨_,copy.seq (one.seq (ev.seq save)),write_same ..,?_⟩
  intro j h₄ h₇ hd
  rw [write_other hd,keep j h₄ h₇]
  simp [v,u,write,h₄,h₇]

theorem powers_eval {β k H W : Nat} {m : Mem} (b : m 1 = β)
    (left : m 8 = ↑(β-k : Nat)) (reg : Addr H W 12) (bits : β+4 ≤ W) :
    ∃ t l, l ≤ 8*β+10 ∧ Eval H W powers m t l ∧ t 2 = 0 ∧ t 3 = 1 ∧
      t 11 = (2:Int)^β ∧ t 12 = (2:Int)^(β-k) ∧
      ∀ j, j < 2 ∨ j = 8 ∨ j = 9 ∨ 13 ≤ j → t j = m j := by
  let u := write m 2 0
  let v := write u 3 1
  have r₁ : Addr H W 1 := reg.down (by decide)
  have r₂ : Addr H W 2 := reg.down (by decide)
  have r₃ : Addr H W 3 := reg.down (by decide)
  have r₈ : Addr H W 8 := reg.down (by decide)
  have r₁₁ : Addr H W 11 := reg.down (by decide)
  have zero : Eval H W (.op (.literal 2 0)) m u 1 :=
    .op (.literal r₂ (reg.down (j:=0) (by decide)).data)
  have one : Eval H W (.op (.literal 3 1)) u v 1 := .op (.literal r₃ r₁.data)
  obtain ⟨s,first,full,keep⟩ := compute_eval (m:=v) (by simp [v,u,write])
    (by simp [v]) (by simp [v,u,write,b]) reg bits (Nat.le_refl β) r₁ r₁₁
  have z : s 2 = 0 := by rw [keep 2 (by decide) (by decide) (by decide)]; simp [v,u,write]
  have o : s 3 = 1 := by rw [keep 3 (by decide) (by decide) (by decide)]; simp [v]
  have rem : s 8 = ↑(β-k : Nat) := by
    rw [keep 8 (by decide) (by decide) (by decide)]
    simp [v,u,write,left]
  obtain ⟨t,second,part,frame⟩ := compute_eval z o rem reg bits (Nat.sub_le _ _) r₈ reg
  refine ⟨t,_,?_,zero.seq (one.seq (first.seq second)),?_,?_,?_,part,?_⟩
  · omega
  · exact (frame 2 (by decide) (by decide) (by decide)).trans z
  · exact (frame 3 (by decide) (by decide) (by decide)).trans o
  · exact (frame 11 (by decide) (by decide) (by decide)).trans full
  · intro j hj
    rw [frame j (by omega) (by omega) (by omega),keep j (by omega) (by omega) (by omega)]
    simp [v,u,write,show j ≠ 2 by omega,show j ≠ 3 by omega]

end MSSC.RAM.Flow.Scale
