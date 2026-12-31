import MSSC.CyclicCost

/-! Cost of cyclic convolution for a modulus bounded by a polynomial
times a power of two. The digit width is a fixed positive parameter.
The extra factor from the output alphabet contributes at most one
additional bit per digit. -/

namespace MSSC.Cyclic

private theorem depth_log {P Q e d a n : Nat} (pos : 0 < Q)
    (ha : 0 < a) (he : e ≤ n) (limit : Q ≤ P^d * 2^e) :
    depth a Q ≤ d*(P.log2+1) + n/a + 1 := by
  have log : Q.log2 ≤ d*(P.log2+1) + e := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [Nat.pow_add, Nat.mul_comm d, Nat.pow_mul]
    exact Nat.le_trans (Nat.log2_self_le (by omega)) (Nat.le_trans limit
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) d)))
  unfold depth
  apply Nat.succ_le_succ
  apply (Nat.div_le_iff_le_mul_add_pred ha).mpr
  rw [Nat.mul_add]
  have := Nat.le_mul_of_pos_left (d*(P.log2+1)) ha
  have := Nat.div_add_mod n a
  have := Nat.mod_lt n ha
  omega

private theorem depth_power {P Q d a n : Nat} (base : 2 ≤ P)
    (bound : depth a Q ≤ d*(P.log2+1) + n/a + 1) :
    2^depth a Q ≤ P^(2*d+1) * 2^(n/a) := by
  have bit : 2^(P.log2+1) ≤ P^2 := by
    rw [Nat.pow_succ, Nat.pow_two]
    exact Nat.mul_le_mul (Nat.log2_self_le (by omega)) base
  calc
    _ ≤ 2^((P.log2+1)*d+1+n/a) :=
      Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_comm _ d]; omega)
    _ = ((2^(P.log2+1))^d * 2) * 2^(n/a) := by
      rw [Nat.pow_add _ _ (n/a), Nat.pow_succ, Nat.pow_mul]
    _ ≤ _ := by
      rw [Nat.pow_succ P (2*d), Nat.pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left bit _) base)

private theorem depth_poly {P Q d a n : Nat} (base : 2 ≤ P) (large : n+1 ≤ P)
    (bound : depth a Q ≤ d*(P.log2+1) + n/a + 1) :
    depth a Q ≤ P^(d+2) := by
  have log : P.log2+1 ≤ P := (Nat.log2_lt (by omega : P ≠ 0)).mpr Nat.lt_two_pow_self
  have small : d ≤ P^d :=
    Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left base _)
  have left : d*(P.log2+1) ≤ P^(d+1) := by
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul small log
  have right : n/a+1 ≤ P^(d+1) :=
    Nat.le_trans (Nat.succ_le_succ (Nat.div_le_self n a))
      (Nat.le_trans large (Nat.le_self_pow (by omega) P))
  rw [Nat.pow_succ P (d+1)]
  exact Nat.le_trans (by omega) (Nat.mul_le_mul_left _ base)

private theorem overhead {P Q d a : Nat} (base : 2 ≤ P) (small : depth a Q ≤ P^(d+2)) :
    max (multiplier (2^a) (depth a Q)) (depth a Q+6) ≤ P^(d+2+a+4) := by
  have prod : depth a Q * 2^a ≤ P^(d+2+a) := by
    rw [Nat.pow_add _ _ a]
    exact Nat.mul_le_mul small (Nat.pow_le_pow_left base a)
  have r := Nat.two_pow_pos a
  have first := Nat.le_mul_of_pos_right (depth a Q) r
  have one := Nat.one_le_pow (d+2+a) P (by omega)
  have digit : 2^a+2^a+size (2^a) ≤ 4*2^a := by unfold size degree; omega
  have twice := Nat.mul_le_mul_left (2*depth a Q) digit
  rw [Nat.mul_assoc 2 _ (4*2^a), Nat.mul_left_comm (depth a Q) 4] at twice
  rw [Nat.pow_add P _ 4]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base 4))
  unfold multiplier
  omega

private theorem combined {n β Q e d a : Nat} (pos : 0 < Q) (ha : 0 < a)
    (he : e ≤ n) (limit : Q ≤ (n+β+2)^d * 2^e) :
    max (multiplier (2^a) (depth a Q)) (depth a Q+6) * (Q*2^a*2^depth a Q) ≤
      (n+β+2)^(4*d+2*a+30) * 2^(e+n/a) := by
  let P := n+β+2
  have base : 2 ≤ P := by unfold P; omega
  have log := depth_log pos ha he limit
  have volume := Nat.mul_le_mul (Nat.mul_le_mul limit (Nat.pow_le_pow_left base a))
    (depth_power base log)
  have cost := overhead base (depth_poly base (by unfold P; omega) log)
  refine Nat.le_trans (Nat.mul_le_mul cost volume) ?_
  change P^(d+2+a+4) * (P^d * 2^e * P^a * (P^(2*d+1) * 2^(n/a))) ≤ _
  rw [Nat.mul_right_comm (P^d) (2^e), Nat.mul_mul_mul_comm (P^d * P^a),
    ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))

theorem solve_rate {n β Q e d a : Nat} (pos : 0 < Q) (ha : 0 < a) (he : e ≤ n)
    (limit : Q ≤ (n+β+2)^d * 2^e) (f g : Fin Q → Int) :
    (solve a pos f g).2 ≤ (n+β+2)^(4*d+2*a+30) * 2^(e+n/a) :=
  Nat.le_trans (solve_cost ha pos f g)
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)) (combined pos ha he limit))

theorem storage_rate {n β Q e d a : Nat} (pos : 0 < Q) (ha : 0 < a) (he : e ≤ n)
    (limit : Q ≤ (n+β+2)^d * 2^e) :
    Kron.Factor.storage (2^a) (2^a) (size (2^a)) (size (2^a)) (depth a Q) ≤
      (n+β+2)^(4*d+2*a+30) * 2^(e+n/a) :=
  Nat.le_trans (storage_bound _ _)
    (Nat.le_trans (Nat.mul_le_mul (Nat.le_max_right _ _) (digit_volume a pos))
      (combined pos ha he limit))

end MSSC.Cyclic
