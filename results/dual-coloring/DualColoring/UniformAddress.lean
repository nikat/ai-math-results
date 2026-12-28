import DualColoring.UniformTrial

/-!
# Word ranges used by the uniform computation

The ordered layout gives an exact offset, including for the empty mask.
The bounds below concern the logical array offsets, field codes and step
counter. The costed array model allocates fresh cells and uses handles.
-/
namespace DualColoring.Uniform
open Binary RAM RAM.Word Square Convolution

theorem mask_address {t : Nat} {s : Mask} (hs : s ∈ masks (layout t)) :
    index s < 2^t := by
  have e := (List.getElem?_eq_some_iff.mp (at_index hs)).choose
  rwa [size_masks] at e

theorem extent (t : Nat) (f : Mask → Work Nat) :
    (tab t f).val.size = 2^t := by
  simp only [tab,bind_val,tick_val,walk_val,enumerate_val,List.size_toArray,
    List.length_map,size_masks]

theorem mask_access {t : Nat} {s : Mask} (hs : s ∈ masks (layout t))
    (f : Mask → Work Nat) :
    (tab t f).val[index s]? = some (f s).val := by
  simp only [tab,bind_val,tick_val,walk_val,enumerate_val,List.getElem?_toArray,
    List.getElem?_map,at_index hs,Option.map_some]

theorem capacity (n k : Nat) : 2^36*(n+1)^7*2^k < 2^width n k := by
  let p := Nat.log2 (n+1)+1
  have h : n+1 ≤ 2^p := Nat.le_of_lt Nat.lt_log2_self
  calc
    _ ≤ 2^36 * (2^p)^7 * 2^k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 7))
    _ = 2^(k + 36 + 7*p) := by
      rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
      congr 1
      rw [Nat.mul_comm p]
      omega
    _ < _ := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

/-- Include the input matrix, tape, both full arithmetic tables and one
coefficient array. Every additional allocation is charged to the loops. -/
theorem ranges (n k : Nat) :
    let q := (generate n).1.tab.q
    2*(n*n) + 2*q^2 + 2^k < 2^width n k := by
  let u := (n+1)^7 * 2^k
  have a : (n+1)^7 ≤ u := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have b : 2^k ≤ u := Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _))
  have c : (n+1)^4 ≤ u := Nat.le_trans
    (Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)) a
  have d : n*n ≤ u := by
    rw [← Nat.pow_two]
    exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ _) 2)
      (Nat.le_trans (Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)) a)
  have e : (generate n).1.tab.q^2 ≤ 2^28*u := by
    rw [generate_order]
    apply Nat.le_trans (Nat.pow_le_pow_left (sample_bounds n).2 2)
    rw [← Nat.pow_mul, Nat.mul_pow]
    exact Nat.mul_le_mul_left _ c
  have z : 2^36 * u < 2^width n k := by
    unfold u
    rw [← Nat.mul_assoc]
    exact capacity n k
  dsimp only
  omega

theorem field_offset {n k i j : Nat}
    (hi : i < (generate n).1.tab.q) (hj : j < (generate n).1.tab.q) :
    address (generate n).1.tab.q i j < 2^width n k := by
  have a := address_lt hi hj
  have := Nat.one_le_pow k 2 (by decide)
  have h := ranges n k
  dsimp only at h
  omega

theorem mask_offset {n k t : Nat} {s : Mask} (ht : t ≤ k) (hs : s ∈ masks (layout t)) :
    index s < 2^width n k := by
  have a := Nat.lt_of_lt_of_le (mask_address hs) (Nat.pow_le_pow_right (by decide) ht)
  have h := ranges n k
  dsimp only at h
  omega

end DualColoring.Uniform
