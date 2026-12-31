import MSSC.FlowRoute

/-! Compute the number of ternary words of length n. Register 12
counts remaining multiplications and register 13 holds the power. -/
namespace MSSC.RAM.Flow.Walk

private def triple : Cmd := .seq (.op (.mul 13 13 7)) (.op (.sub 12 12 3))

def limit : Cmd :=
  .seq (.op (.add 12 0 2))
  (.seq (.op (.literal 13 1))
        (.loop 12 2 triple))

theorem triple_data {n W : Nat} (bits : 2*n+14 ≤ W) (t : Nat) (le : t ≤ 3^n) :
    Data W (t : Int) := by
  have bound : (t : Int).natAbs ≤ 2^(2*n) := by
    rw [Int.natAbs_natCast,Nat.pow_mul]
    exact Nat.le_trans le (Nat.pow_le_pow_left (by decide) n)
  exact Nat.le_trans (Kron.width_of_pow bound) (by omega)

variable {n H W : Nat} {m : Mem}

private theorem count_data (bits : 2*n+14 ≤ W) {r : Nat} (bound : r ≤ n) :
    Data W (r : Int) := by
  change r.log2+2 ≤ W
  have := Nat.log2_le_self r
  omega

private theorem triple_eval {r a : Nat} (z : m 2 = 0) (o : m 3 = 1) (three : m 7 = 3)
    (cnt : m 12 = r) (acc : m 13 = ↑(3^a : Nat)) (reg : Addr H W 13)
    (bits : 2*n+14 ≤ W) (bound : a+r = n) :
    ∃ t, Eval H W (.loop 12 2 triple) m t (4*r+1) ∧ t 13 = ↑(3^n : Nat) ∧
      ∀ j, j ≠ 12 → j ≠ 13 → t j = m j := by
  have r₂ : Addr H W 2 := reg.down (by decide)
  have r₃ : Addr H W 3 := reg.down (by decide)
  have r₇ : Addr H W 7 := reg.down (by decide)
  have r₁₂ : Addr H W 12 := reg.down (by decide)
  induction r generalizing a m with
  | zero =>
    refine ⟨m,.done r₁₂ (by omega),?_,fun _ _ _ => rfl⟩
    rw [← bound,Nat.add_zero,acc]
  | succ r ih =>
    let u := write m 13 ((3^(a+1) : Nat) : Int)
    let v := write u 12 r
    have fit := triple_data bits (3^(a+1)) (Nat.pow_le_pow_right (by decide) (by omega))
    have mul := Eval.binary .mul (m:=m) reg reg r₇ fit
      (by rw [Bin.apply,acc,three,Nat.pow_succ,Int.natCast_mul]; rfl)
    have dec := Eval.binary .sub (m:=u) r₁₂ r₁₂ r₃ (count_data bits (show r ≤ n by omega))
      (by simp [Bin.apply,u,write,cnt,o])
    have vz : v 2 = 0 := by simp [v,u,write,z]
    obtain ⟨t,ev,out,keep⟩ := ih (a:=a+1) vz (by simp [v,u,write,o])
      (by simp [v,u,write,three]) (by simp [v]) (by simp [v,u,write]) (by omega)
    refine ⟨t,?_,out,?_⟩
    · rw [show 4*(r+1)+1 = 1+2+1+(4*r+1) by omega]
      exact .again r₁₂ (by omega) (mul.seq dec) r₂ (Int.le_of_eq vz) ev
    · intro j a b
      rw [keep j a b]
      simp [v,u,write,a,b]

theorem limit_eval (sz : m 0 = n) (z : m 2 = 0) (o : m 3 = 1) (three : m 7 = 3)
    (high : 256*2^n ≤ H) (bits : 2*n+14 ≤ W) :
    ∃ t, Eval H W limit m t (4*n+3) ∧ t 13 = ↑(3^n : Nat) ∧
      (∀ j, j ≠ 12 → j ≠ 13 → t j = m j) := by
  have last := Scale.last_addr n high (W:=W) (by omega)
  have room := Pack.base_room n
  have reg : Addr H W 13 := last.down (by omega)
  let u := write m 12 n
  let v := write u 13 1
  have copy := Eval.binary .add (m:=m) (reg.down (j:=12) (by decide))
    (reg.down (j:=0) (by decide)) (reg.down (j:=2) (by decide))
    (count_data bits (Nat.le_refl n)) (by simp [Bin.apply,sz,z])
  have init : Eval H W (.op (.literal 13 1)) u v 1 :=
    .op (.literal reg (reg.down (j:=1) (by decide)).data)
  obtain ⟨t,ev,out,keep⟩ := triple_eval (m:=v) (r:=n) (a:=0)
    (by simp [v,u,write,z]) (by simp [v,u,write,o]) (by simp [v,u,write,three])
    (by simp [v,u,write]) (by simp [v]) reg bits (by omega)
  rw [show 4*n+3 = 1+(1+(4*n+1)) by omega]
  refine ⟨t,copy.seq (init.seq ev),out,?_⟩
  intro j a b
  rw [keep j a b]
  simp [v,u,write,a,b]

end MSSC.RAM.Flow.Walk
