import MSSC.SlicePower

/-! Initialize the rectangular transform. Register 22 counts the
input entries. Register 23 is restored from the dimension in 29
after computing the count by repeated multiplication. -/
namespace MSSC.RAM.Flow.SliceK

private def countStep : Cmd := .seq (.op (.mul 22 22 24)) (.op (.sub 23 23 3))

def init (p q : Nat) : Cmd :=
  .seq (.op (.literal 22 1))
  (.seq (.op (.add 23 29 2))
  (.seq (.op (.literal 24 p))
  (.seq (.op (.literal 25 q))
  (.seq (.loop 23 2 countStep)
        (.op (.add 23 29 2))))))

private theorem count_data {i W : Nat} (size : i+2 ≤ W) : Data W (i : Int) :=
  Nat.le_trans (Nat.add_le_add_right (Nat.log2_le_self i) 2) size

private theorem count_eval {s n p H W a r : Nat} {m : Mem}
    (zero : m 2 = 0) (one : m 3 = 1) (acc : m 22 = ↑(p^a : Nat))
    (cnt : m 23 = r) (cols : m 24 = p) (pos : 0 < p)
    (last : Addr H W (s+p^n)) (lo : 64 ≤ s) (bits : n+2 ≤ W) (sum : a+r = n) :
    ∃ t, Eval H W (.loop 23 2 countStep) m t (4*r+1) ∧
      t 22 = ↑(p^n : Nat) ∧ (∀ j, j ≠ 22 → j ≠ 23 → t j = m j) := by
  have r₂ : Addr H W 2 := last.down (by omega)
  have r₃ : Addr H W 3 := last.down (by omega)
  have r₂₂ : Addr H W 22 := last.down (by omega)
  have r₂₃ : Addr H W 23 := last.down (by omega)
  have r₂₄ : Addr H W 24 := last.down (by omega)
  induction r generalizing a m with
  | zero =>
    rw [Nat.add_zero] at sum
    subst a
    exact ⟨m,.done r₂₃ (by omega),acc,fun _ _ _ => rfl⟩
  | succ r ih =>
    have step : p^(a+1) ≤ p^n := Nat.pow_le_pow_right pos (by omega)
    have fit : Addr H W (p^(a+1)) := last.down (by omega)
    let u := write m 22 (p^(a+1) : Nat)
    let v := write u 23 r
    have mul := Eval.binary .mul (m:=m) r₂₂ r₂₂ r₂₄ fit.data
      (by rw [Bin.apply,acc,cols,Nat.pow_succ,Int.natCast_mul])
    have sub := Eval.binary .sub (m:=u) r₂₃ r₂₃ r₃ (count_data (i:=r) (by omega))
      (by simp [Bin.apply,u,write,cnt,one])
    have vz : v 2 = 0 := by simp [v,u,write,zero]
    obtain ⟨t,loop,out,keep⟩ := ih (a:=a+1) vz (by simp [v,u,write,one])
      (by simp [v,u,write]) (write_same ..) (by simp [v,u,write,cols]) (by omega)
    rw [show 4*(r+1)+1 = 1+2+1+(4*r+1) by omega]
    refine ⟨_,.again r₂₃ (by omega) (mul.seq sub) r₂ (Int.le_of_eq vz) loop,out,?_⟩
    intro j b c
    rw [keep j b c]
    simp [v,u,write,b,c]

theorem init_eval {s d n p q H W k : Nat} {m : Mem}
    (zero : m 2 = 0) (one : m 3 = 1) (base : m 20 = s) (dst : m 21 = d)
    (len : m 29 = n) (pos : 0 < p) (hp : p ≤ 2^k) (hq : q ≤ 2^k)
    (end1 : Addr H W (s+p^n)) (lo : 64 ≤ s) (bits : k+n+2 ≤ W) :
    ∃ t, Eval H W (init p q) m t (4*n+6) ∧ Head s d (p^n) n p q t ∧
      (∀ j, j < 22 ∨ 25 < j → t j = m j) := by
  have r₂ : Addr H W 2 := end1.down (by omega)
  have r₂₂ : Addr H W 22 := end1.down (by omega)
  have r₂₃ : Addr H W 23 := end1.down (by omega)
  have r₂₄ : Addr H W 24 := end1.down (by omega)
  have r₂₅ : Addr H W 25 := end1.down (by omega)
  have r₂₉ : Addr H W 29 := end1.down (by omega)
  have dn : Data W (n : Int) := count_data (by omega)
  have dp : Data W (p : Int) := Nat.le_trans (Kron.width_of_pow (m:=k) (by simpa using hp)) (by omega)
  have dq : Data W (q : Int) := Nat.le_trans (Kron.width_of_pow (m:=k) (by simpa using hq)) (by omega)
  let s₁ := write m 22 1
  let s₂ := write s₁ 23 n
  let s₃ := write s₂ 24 p
  let s₄ := write s₃ 25 q
  have e₁ : Eval H W (.op (.literal 22 1)) m s₁ 1 :=
    .op (.literal r₂₂ (end1.down (j:=1) (by omega)).data)
  have e₂ := Eval.binary .add (m:=s₁) r₂₃ r₂₉ r₂ dn
    (by simp [Bin.apply,s₁,write,len,zero])
  have e₃ : Eval H W (.op (.literal 24 p)) s₂ s₃ 1 := .op (.literal r₂₄ dp)
  have e₄ : Eval H W (.op (.literal 25 q)) s₃ s₄ 1 := .op (.literal r₂₅ dq)
  have hold (j : Nat) (hj : j < 22 ∨ 25 < j) : s₄ j = m j := by
    simp [s₄,s₃,s₂,s₁,write,show j ≠ 22 by omega,show j ≠ 23 by omega,
      show j ≠ 24 by omega,show j ≠ 25 by omega]
  obtain ⟨u,loop,out,keep⟩ := count_eval (a:=0) (r:=n)
    ((hold 2 (by decide)).trans zero) ((hold 3 (by decide)).trans one)
    (by simp [s₄,s₃,s₂,s₁,write]) (by simp [s₄,s₃,s₂,write])
    (by simp [s₄,s₃,write]) pos end1 lo (by omega) (Nat.zero_add n)
  have frame (j : Nat) (hj : j < 22 ∨ 25 < j) : u j = m j :=
    (keep j (by omega) (by omega)).trans (hold j hj)
  have copy := Eval.binary .add (m:=u) r₂₃ r₂₉ r₂ dn
    (by simp [Bin.apply,frame 29 (by decide),frame 2 (by decide),len,zero])
  rw [show 4*n+6 = 1+(1+(1+(1+((4*n+1)+1)))) by omega]
  have same (j : Nat) (hj : j < 22 ∨ 25 < j) : write u 23 n j = m j :=
    (write_other (by omega) _ _).trans (frame j hj)
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (loop.seq copy)))),?_,same⟩
  refine ⟨(same 2 (by decide)).trans zero,(same 3 (by decide)).trans one,
    (same 20 (by decide)).trans base,(same 21 (by decide)).trans dst,
    (write_other (by decide) _ _).trans out,write_same ..,?_,?_⟩
  · simp [write,keep 24 (by decide) (by decide),s₄,s₃]
  · simp [write,keep 25 (by decide) (by decide),s₄]

end MSSC.RAM.Flow.SliceK
