import MSSC.PackCost

/-! A self-contained strict rectangular polynomial certificate. All
parameters are positive integers. Rational rates are represented by
clearing one common denominator. -/
namespace MSSC.Pack
namespace Rates
variable {A B C P n m a : Nat} {D : Schedule}

theorem dimension (upper : 2^(m*P) ≤ 2^P*D.size n)
    (h : absorbs ((2^P*D.constant)^A) 0 ((startCost D)^A) (a^P*(endCost D)^A) n) :
    2^(m*A) ≤ a^n := by
  have g := Nat.pow_le_pow_left
    (Nat.le_trans (Nat.mul_le_mul_right ((endCost D)^n) upper)
      (show 2^P*D.size n*(endCost D)^n ≤ 2^P*(D.constant*(startCost D)^n) from by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (D.geometric n))) A
  have p : (2^(m*A))^P*((endCost D)^n)^A < (a^n)^P*((endCost D)^n)^A := by
    simp only [absorbs,Nat.pow_zero,Nat.mul_one] at h
    simp only [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm,Nat.mul_left_comm] at g h ⊢
    exact Nat.lt_of_le_of_lt g h
  have r := Nat.lt_of_mul_lt_mul_right p
  apply Nat.le_of_not_lt
  intro le
  exact Nat.not_le_of_lt r (Nat.pow_le_pow_left (Nat.le_of_lt le) _)

theorem tile (p : 0 < P) (g : Suitable D A B C P) :
    ∃ n m, 0 < m ∧ 2^(m*A) ≤ D.byDim^n ∧ 2^(m*B) ≤ D.bx^n ∧
      2^(m*C) ≤ D.bz^n ∧ D.size n < 2^(m*P) := by
  obtain ⟨n,_,_,x,y,z⟩ := simultaneous (a:=(2^P*D.constant)^B) (b:=(2^P*D.constant)^A)
    (c:=(2^P*D.constant)^C) (Nat.pow_pos D.cost_pos_start) (Nat.pow_pos D.cost_pos_start)
    (Nat.pow_pos D.cost_pos_start) g.x g.y g.z 0 (Nat.succ_pos 0)
  obtain ⟨m,pm,low,up⟩ := dyadic p (D.size_pos n)
  exact ⟨n,m,pm,dimension up y,dimension up x,dimension up z,low⟩

end Rates

/-- For row, column and inner exponents A, B, C every integer P
strictly above (AB+BC+CA)²/(4ABC) is attained at some positive scale.
No rank theorem is a hypothesis of this statement. -/
theorem rectangular_rate (A B C P : Nat) (pa : 0 < A) (pb : 0 < B) (pc : 0 < C)
    (h : (A*B+B*C+C*A)^2 < 4*A*B*C*P) :
    ∃ m, 0 < m ∧ ∃ F : Formula (rectangle (2^(m*A)) (2^(m*B)) (2^(m*C))),
      F.rows.length < 2^(m*P) := by
  have pp := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h)
  obtain ⟨D,g⟩ := Rates.chooseSchedule pa pb pc h
  obtain ⟨n,m,pm,x,y,z,small⟩ := Rates.tile pp g
  obtain ⟨F,f⟩ := D.rectangle_budget n x y z
  exact ⟨m,pm,F,Nat.lt_of_le_of_lt f small⟩

end MSSC.Pack
