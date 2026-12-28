import DualColoring.GraphRAM

/-!
# A polynomial prefactor and an explicit address width

The budget allows twenty-six word operations per arithmetic instruction,
per field table entry pair, per vertex pair, and for finalization. The
bound uses only k ≤ n and the explicit order bound for the sample field.
-/

namespace DualColoring.RAM

def ticks (n k : Nat) := 26 * (lengthBound n k + (maxOrder n)^2 + n*n + 1)

private theorem prep_bound {n k : Nat} (h : k ≤ n) :
    prep n k ≤ 32969 * (n+1)^7 := by
  let z := n+1
  have hn : n ≤ z := Nat.le_succ _
  have hk : k+1 ≤ z := Nat.succ_le_succ h
  have hk2 : k^2 ≤ z^2 := Nat.pow_le_pow_left (Nat.le_trans h hn) 2
  have one : 1 ≤ z^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have price := Nat.add_le_add_right one (maxOrder n * 2)
  have a := Nat.mul_le_mul_right (200 * z^6) hn
  have b := Nat.mul_le_mul hn (Nat.mul_le_mul hk (Nat.mul_le_mul hk2 price))
  refine Nat.le_trans (Nat.add_le_add a b) ?_
  change z * (200 * z^6) + z * (z * (z^2 * (z^2 + (128*z)^2 * 2))) ≤ 32969 * z^7
  have hz := Nat.pow_le_pow_right (show z > 0 from Nat.succ_pos _) (by decide : 6 ≤ 7)
  calc
    _ = 200*z^7 + 32769*z^6 := by grind
    _ ≤ _ := by omega

private theorem work_bound {n k : Nat} (h : k ≤ n) :
    work n k ≤ 32 * (n+1)^5 := by
  let z := n+1
  have hn : n ≤ z := Nat.le_succ _
  have hk : k ≤ z := Nat.le_trans h hn
  have hk2 : k^2 ≤ z^2 := Nat.pow_le_pow_left hk 2
  have hs : (k+1)^2 ≤ z^2 := Nat.pow_le_pow_left (Nat.succ_le_succ h) 2
  have one : 1 ≤ z^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have a := Nat.mul_le_mul_left 12 hs
  have b := Nat.mul_le_mul hk (Nat.add_le_add (Nat.mul_le_mul_right 3 hn)
    (Nat.mul_le_mul_right 4 hk2))
  have c := Nat.add_le_add (Nat.mul_le_mul hk2
    (Nat.add_le_add (Nat.mul_le_mul_left 8 hs) one)) (Nat.mul_le_mul_right 4 hk2)
  refine Nat.le_trans (Nat.mul_le_mul hn (Nat.add_le_add (Nat.add_le_add a b) c)) ?_
  have hz := Nat.pow_le_pow_right (show z > 0 from Nat.succ_pos _) (by decide : 3 ≤ 5)
  have hw := Nat.pow_le_pow_right (show z > 0 from Nat.succ_pos _) (by decide : 4 ≤ 5)
  calc
    _ = 19*z^3 + 4*z^4 + 9*z^5 := by grind
    _ ≤ 32*z^5 := by omega

private theorem length_bound {n k : Nat} (h : k ≤ n) :
    lengthBound n k ≤ 33007 * (n+1)^8 * 2^k := by
  let z := n+1
  have pos : z > 0 := Nat.succ_pos _
  have two := Nat.one_le_pow k 2 (by decide)
  have hz : z^7 ≤ z^7 * 2^k := Nat.le_mul_of_pos_right _ two
  have one := Nat.one_le_pow 7 z pos
  have prep' : prep n k ≤ 32969 * z^7 := prep_bound h
  have w : work n k * 2^k ≤ 32 * (z^7 * 2^k) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (work_bound h)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by decide))))
  have job : prep n k + work n k * 2^k + 2 ≤ 33003 * (z^7 * 2^k) := by omega
  have priced : z * (prep n k + work n k * 2^k + 2) ≤ 33003 * (z^8 * 2^k) := by
    refine Nat.le_trans (Nat.mul_le_mul_left z job) (Nat.le_of_eq ?_)
    rw [Nat.pow_succ z 7]
    generalize z^7 = y
    grind
  have small : z^4 ≤ z^8 * 2^k := Nat.le_trans (Nat.pow_le_pow_right pos (by decide))
    (Nat.le_mul_of_pos_right _ two)
  change 4*z^4 + z * (prep n k + work n k * 2^k + 2) ≤ 33007 * z^8 * 2^k
  rw [Nat.mul_assoc 33007]
  omega

/-- Keep the polynomial overhead separate. In particular the size of the
field tables contributes nothing to the coefficient of the exponential. -/
theorem split_bound (n k : Nat) (h : k ≤ n) :
    ticks n k ≤ 2^33 * (n+1)^8 + 832 * (n+1)^6 * 2^k := by
  let z := n+1
  have pos : z > 0 := Nat.succ_pos _
  have z1 : z ≤ z^8 := Nat.le_pow (by decide)
  have z4 : z^4 ≤ z^8 := Nat.pow_le_pow_right pos (by decide)
  have z2 : n*n ≤ z^8 := by
    rw [← Nat.pow_two]
    exact Nat.le_trans (Nat.pow_le_pow_left (show n ≤ z from Nat.le_succ _) 2)
      (Nat.pow_le_pow_right pos (by decide))
  have q : (maxOrder n)^2 = 268435456 * z^4 := by
    change ((128*z)^2)^2 = _
    rw [← Nat.pow_mul, Nat.mul_pow]
  have p : z * prep n k ≤ 32969 * z^8 := by
    refine Nat.le_trans (Nat.mul_le_mul_left z (prep_bound h)) (Nat.le_of_eq ?_)
    change z * (32969 * z^7) = _
    grind
  have m : z * (work n k * 2^k) ≤ 32 * z^6 * 2^k := by
    refine Nat.le_trans (Nat.mul_le_mul_left z (Nat.mul_le_mul_right (2^k) (work_bound h)))
      (Nat.le_of_eq ?_)
    change z * (32*z^5 * 2^k) = _
    grind
  change 26 * (4*z^4 + z * (prep n k + work n k * 2^k + 2) +
    (maxOrder n)^2 + n*n + 1) ≤ 2^33 * z^8 + 832 * z^6 * 2^k
  rw [Nat.mul_assoc 32] at m
  rw [Nat.mul_add z _ 2, Nat.mul_add z, Nat.mul_assoc 832]
  omega

/-- The constant includes room for both scalar operation tables. -/
theorem ticks_bound (n k : Nat) (h : k ≤ n) :
    ticks n k ≤ 2^33 * (n+1)^8 * 2^k := by
  let z := n+1
  have pos : z > 0 := Nat.succ_pos _
  have two := Nat.one_le_pow k 2 (by decide)
  have hz : z^8 ≤ z^8 * 2^k := Nat.le_mul_of_pos_right _ two
  have one := Nat.one_le_pow 8 z pos
  have q : (maxOrder n)^2 = 268435456 * z^4 := by
    change ((128*z)^2)^2 = _
    rw [← Nat.pow_mul, Nat.mul_pow]
  have small : z^4 ≤ z^8 := Nat.pow_le_pow_right pos (by decide)
  have pairs : n*n ≤ z^8 := by
    rw [← Nat.pow_two]
    exact Nat.le_trans (Nat.pow_le_pow_left (show n ≤ z from Nat.le_succ _) 2)
      (Nat.pow_le_pow_right pos (by decide))
  have length : lengthBound n k ≤ 33007 * z^8 * 2^k := length_bound h
  rw [Nat.mul_assoc] at length
  change 26 * (lengthBound n k + (maxOrder n)^2 + n*n + 1) ≤ 2^33 * z^8 * 2^k
  rw [Nat.mul_assoc (2^33)]
  omega

/-- A word holding a budgeted address uses k + O(log(n+1)) bits. -/
theorem word_bound (n k : Nat) (h : k ≤ n) :
    ticks n k < 2^(k + 33 + 8*(Nat.log2 (n+1)+1) + 1) := by
  let b := Nat.log2 (n+1)+1
  have le : n+1 ≤ 2^b := Nat.le_of_lt Nat.lt_log2_self
  refine Nat.lt_of_le_of_lt (ticks_bound n k h) ?_
  calc
    _ ≤ 2^33 * (2^b)^8 * 2^k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 8))
    _ = 2^(k + 33 + 8*b) := by
      rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
      congr 1
      rw [Nat.mul_comm b]
      omega
    _ < 2^(k + 33 + 8*b + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

end DualColoring.RAM
