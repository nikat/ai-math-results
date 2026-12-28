import DualColoring.ResidualRAM

/-!
# Isolating the exponential term

All terms indexed by the field size occur in the polynomial part. The search
polynomial also includes the price of scanning earlier vertices without
graph-dependent addresses and dispatch over all possible residual orders.
-/

namespace DualColoring.RAM

def maxOrder (n : Nat) := (128 * (n+1))^2

def prep (n k : Nat) :=
  n * (200 * (n+1)^6) + n * ((k+1) * (k^2 * (1 + maxOrder n * 2)))

def work (n k : Nat) :=
  n * (12 * (k+1)^2 + k * (n * 3 + k^2 * 4) +
    (k^2 * (8 * (k+1)^2 + 1) + k^2 * 4))

theorem residual_bound {N t q n k : Nat} (hn : N ≤ n) (ht : t ≤ k)
    (hq : q ≤ maxOrder n) :
    residualCost N t q ≤ prep n k + work n k * 2^k := by
  have mono : residualCost N t q ≤ residualCost n k (maxOrder n) := by
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) ht
    have h2 := Nat.pow_le_pow_left ht 2
    have hs := Nat.pow_le_pow_left (Nat.succ_le_succ ht) 2
    have h6 := Nat.pow_le_pow_left (Nat.succ_le_succ hn) 6
    unfold residualCost vertexCost stageCost rowCost
    have u := Nat.le_refl (4:Nat)
    have b := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 8) hs) he
    have row := Nat.add_le_add (Nat.mul_le_mul h2
        (Nat.add_le_add_left (Nat.mul_le_mul_right 2 hq) 1))
      (Nat.mul_le_mul h2 (Nat.mul_le_mul_left 4 he))
    have ad := Nat.mul_le_mul (Nat.mul_le_mul u hs) he
    have m := Nat.mul_le_mul hn (Nat.mul_le_mul_left 3 he)
    have fac := Nat.mul_le_mul h2 (Nat.add_le_add b he)
    have v := Nat.add_le_add ad (Nat.add_le_add
      (Nat.mul_le_mul ht (Nat.add_le_add m row)) (Nat.add_le_add fac row))
    exact Nat.add_le_add (Nat.mul_le_mul hn (Nat.mul_le_mul_left 200 h6))
      (Nat.add_le_add (Nat.mul_le_mul hn v) (Nat.mul_le_mul hn b))
  refine Nat.le_trans mono (Nat.le_of_eq ?_)
  unfold residualCost vertexCost stageCost rowCost prep work
  generalize 2^k = z
  generalize maxOrder n = q'
  grind

end DualColoring.RAM
