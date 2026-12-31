import DualColoring.DirectBudget

/-!
# An explicit seventh-degree envelope

The logarithm accounts for the recursive field implementation. Everything
else is bounded by a fixed seventh power, besides the table dimension.
-/

namespace DualColoring.Direct.Fast

theorem levels_le (k : Nat) : levels k ≤ k+1 :=
  (Nat.log2_lt (Nat.succ_ne_zero k)).mpr Nat.lt_two_pow_self

theorem bitsLevels (k : Nat) : bitsCap k ≤ 22*levels k := by
  unfold bitsCap levels
  omega

theorem bitsLinear (k : Nat) : bitsCap k ≤ 22*(k+1) :=
  Nat.le_trans (bitsLevels k) (Nat.mul_le_mul_left _ (levels_le k))

theorem setup_rate (k : Nat) :
    setupWork (alphabetCap k) (bitsCap k) ≤ 140000000*(k+1)^7 := by
  refine Nat.le_trans (Nat.add_le_add (Nat.le_refl (setupRate (alphabetCap k)))
    (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (bitsLinear k) 3))) ?_
  unfold setupRate alphabetCap edgeCap
  grind

theorem arithmetic_rate (k : Nat) : arithmeticRate (bitsCap k) ≤ 700000*(levels k)^3 := by
  refine Nat.le_trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (bitsLevels k) 3)) 1) ?_
  unfold levels
  grind

theorem init_rate (k : Nat) :
    initWork (bitsCap k) (vertexCap k) k (edgeCap k) ≤ 3000*(k+1)^4 := by
  refine Nat.le_trans (Nat.add_le_add
    (Nat.mul_le_mul_left k (Nat.add_le_add_right (Nat.mul_le_mul_left 32 (bitsLinear k)) 4))
    (Nat.le_refl (weightBudget (vertexCap k) k (edgeCap k)))) ?_
  unfold weightBudget vertexCap edgeCap
  grind

theorem pass_rate (k : Nat) :
    passRate (bitsCap k) (vertexCap k) k (edgeCap k) ≤ 21000*(k+1)^4 := by
  refine Nat.le_trans (pass_mono (bitsLinear k) (Nat.le_refl (vertexCap k))
    (Nat.le_refl k) (Nat.le_refl (edgeCap k))) ?_
  unfold passRate productRate vertexCap edgeCap
  grind

theorem solve_rate (k : Nat) :
    solveRate (bitsCap k) (vertexCap k) k (edgeCap k) ≤ 9500000*(k+1)^7 := by
  refine Nat.le_trans (Nat.mul_le_mul_left
    (64*(k+1)*(edgeCap k+vertexCap k+1)) (pass_rate k)) ?_
  unfold vertexCap edgeCap
  grind

theorem coefficient_bound (k : Nat) :
    coefficient k ≤ 10^13*(k+1)^7*(levels k)^3 := by
  have init := Nat.le_trans (init_rate k) (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (Nat.succ_pos k) (by decide : 4≤7)))
  have a := Nat.le_trans (setup_rate k)
    (Nat.le_mul_of_pos_right _ (show 0 < (levels k)^3 from Nat.pow_pos (Nat.succ_pos _)))
  refine Nat.le_trans (Nat.add_le_add a (Nat.mul_le_mul (arithmetic_rate k)
    (Nat.add_le_add init (solve_rate k)))) ?_
  generalize (k+1)^7 = u
  generalize (levels k)^3 = v
  grind

end DualColoring.Direct.Fast
