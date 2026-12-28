import Std

/-!
Integer comparisons for the two exponential cost caps. The loss is a
number of additional binary exponent units at the specified input size.
The multiplier P may already include the polynomial cost at that size.
-/
namespace MSSC

private theorem swapPowers (a i j : Nat) : (a ^ i) ^ j = (a ^ j) ^ i := by
  rw [← Nat.pow_mul, Nat.mul_comm i j, Nat.pow_mul]

private theorem absorbPower {x P e n K u v p q : Nat}
    (positive : v ≠ 0)
    (cross : 2 ^ u * q ^ v ≤ p ^ v)
    (slope : e * v ≤ K * v + u * n)
    (cap : x ≤ P * 2 ^ e) :
    x * q ^ n ≤ (P * 2 ^ K) * p ^ n := by
  have raised : (2 ^ e * q ^ n) ^ v ≤ (2 ^ K * p ^ n) ^ v := by
    calc
      (2 ^ e * q ^ n) ^ v = 2 ^ (e * v) * (q ^ v) ^ n := by
        rw [Nat.mul_pow, ← Nat.pow_mul 2 e v, swapPowers q n v]
      _ ≤ 2 ^ (K * v + u * n) * (q ^ v) ^ n :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 2 > 0) slope)
      _ = (2 ^ K) ^ v * (2 ^ u * q ^ v) ^ n := by
        rw [Nat.pow_add, Nat.pow_mul 2 K v, Nat.pow_mul 2 u n,
            Nat.mul_assoc, Nat.mul_pow]
      _ ≤ (2 ^ K) ^ v * (p ^ v) ^ n :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cross n)
      _ = (2 ^ K * p ^ n) ^ v := by
        rw [Nat.mul_pow, swapPowers p v n]
  have unraised : 2 ^ e * q ^ n ≤ 2 ^ K * p ^ n := by
    apply Nat.le_of_not_gt
    intro bad
    exact Nat.not_lt_of_ge raised (Nat.pow_lt_pow_left bad positive)
  calc
    x * q ^ n ≤ (P * 2 ^ e) * q ^ n := Nat.mul_le_mul_right _ cap
    _ = P * (2 ^ e * q ^ n) := Nat.mul_assoc _ _ _
    _ ≤ P * (2 ^ K * p ^ n) := Nat.mul_le_mul_left P unraised
    _ = (P * 2 ^ K) * p ^ n := (Nat.mul_assoc _ _ _).symm

set_option exponentiation.threshold 4096 in
theorem timeSlope : (2 : Nat) ^ 2828 * 100000 ^ 1905 ≤ 279823 ^ 1905 := by
  decide +kernel

set_option exponentiation.threshold 4096 in
theorem spaceSlope : (2 : Nat) ^ 487 * 1000 ^ 355 ≤ 2588 ^ 355 := by
  decide +kernel

private theorem timeExponentBound {n K loss t : Nat}
    (small : loss * 3000000 ≤ n + K)
    (rounded : t * 1000000 ≤ 1484514 * n) :
    (t + loss) * 1905 ≤ K * 1905 + 2828 * n := by
  set_option maxRecDepth 4000 in omega

private theorem spaceExponentBound {n K loss t : Nat}
    (small : loss * 3000000 ≤ n + K)
    (rounded : t * 1000000 ≤ 1371800 * n) :
    (t + loss) * 355 ≤ K * 355 + 487 * n := by
  set_option maxRecDepth 4000 in omega

theorem absorbTime {n K P loss x : Nat}
    (small : loss * 3000000 ≤ n + K)
    (cap : x ≤ P * 2 ^ (1484514 * n / 1000000 + loss)) :
    x * 100000 ^ n ≤ (P * 2 ^ K) * 279823 ^ n := by
  refine absorbPower (u := 2828) (v := 1905) (q := 100000) (p := 279823)
    (n := n) (P := P) (K := K) (e := 1484514 * n / 1000000 + loss)
    (by decide) timeSlope ?_ cap
  exact timeExponentBound small (Nat.div_mul_le_self (1484514 * n) 1000000)

theorem absorbSpace {n K P loss y : Nat}
    (small : loss * 3000000 ≤ n + K)
    (cap : y ≤ P * 2 ^ (1371800 * n / 1000000 + loss)) :
    y * 1000 ^ n ≤ (P * 2 ^ K) * 2588 ^ n := by
  refine absorbPower (u := 487) (v := 355) (q := 1000) (p := 2588)
    (n := n) (P := P) (K := K) (e := 1371800 * n / 1000000 + loss)
    (by decide) spaceSlope ?_ cap
  exact spaceExponentBound small (Nat.div_mul_le_self (1371800 * n) 1000000)

theorem absorb {n K P loss x y : Nat}
    (small : loss * 3000000 ≤ n + K)
    (timeCap : x ≤ P * 2 ^ (1484514 * n / 1000000 + loss))
    (spaceCap : y ≤ P * 2 ^ (1371800 * n / 1000000 + loss)) :
    x * 100000 ^ n ≤ (P * 2 ^ K) * 279823 ^ n ∧
    y * 1000 ^ n ≤ (P * 2 ^ K) * 2588 ^ n :=
  ⟨absorbTime small timeCap, absorbSpace small spaceCap⟩

end MSSC
