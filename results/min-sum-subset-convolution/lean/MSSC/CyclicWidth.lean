import MSSC.CyclicFold

/-! Bounds for the grid transforms, partial scatter accumulators,
powers of the positive denominator, and final signed quotients. The
constant depends only on the chosen digit radix. -/
namespace MSSC.Cyclic
open Kron

variable {r d Q w : Nat}

def widthConstant (r : Nat) : Nat :=
  max (factor r).widthConstant ((scale (degree r)).natAbs.log2 + 1)

def exponent (r d w : Nat) : Nat := 7*widthConstant r*d + 2*w

theorem value_bound (hr : 0 < r) (z : Word (size r) d) : value r z + 2 ≤ 2*r^d := by
  induction d with
  | zero => simp [value]
  | succ d ih =>
    have h := Nat.mul_le_mul_left r (ih (fun i => z i.castSucc))
    have top := (z (Fin.last d)).isLt
    unfold size degree at top
    rw [value,Nat.pow_succ']
    rw [Nat.mul_add,Nat.mul_left_comm r 2] at h
    omega

theorem input_bound (r d : Nat) {f : Fin Q → Int} (hf : ∀ i, (f i).natAbs ≤ 2^w)
    (x : Word r d) : (read r d (input r d f) x).natAbs ≤ 2^w := by
  rw [input,read_columns,padded]
  split
  · exact hf _
  · simp

theorem execute_safe (r d : Nat) {f g : Fin Q → Int}
    (hf : ∀ i, (f i).natAbs ≤ 2^w) (hg : ∀ i, (g i).natAbs ≤ 2^w) :
    (factor r).SafeExecution (6*widthConstant r*d+2*w) d (input r d f) (input r d g) := by
  apply ((factor r).execute_safe d _ _ w (input_bound r d hf) (input_bound r d hg)).mono
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.le_max_left ..))) _

private theorem row_bound (r d : Nat) (xs : List (Word (size r) d)) (k : Fin Q)
    (a : Grid (size r) d) (B : Nat) (ha : ∀ z, (read (size r) d a z).natAbs ≤ B) :
    (xs.map (fun z => read (size r) d a z * residue r k z)).sum.natAbs ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    refine Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add ?_ ih)
    unfold residue
    split
    · rw [Int.mul_one]; exact ha _
    · simp

/-- The bound also applies to every partial sum, without cancellation. -/
theorem scatter_bound (pos : 0 < Q) {f g : Fin Q → Int}
    (hf : ∀ i, (f i).natAbs ≤ 2^w) (hg : ∀ i, (g i).natAbs ≤ 2^w)
    {xs : List (Word (size r) d)} (sub : xs.Sublist (outputWords r d)) (k : Fin Q) :
    ((xs.foldl (addAt pos (transformed r d f g).1) (Vector.replicate Q 0))[k.val]).natAbs ≤
      2^exponent r d w := by
  have card := sub.length_le
  rw [outputWords_length] at card
  have size_le : size r ≤ 2^widthConstant r :=
    Nat.le_trans (factor r).widthConstant_spec.2.2.1
      (Nat.pow_le_pow_right (by decide) (Nat.le_max_left ..))
  have count := Nat.le_trans card (Nat.pow_le_pow_left size_le d)
  rw [fold_get,Vector.getElem_replicate,Int.zero_add]
  refine Nat.le_trans (row_bound r d xs k _ _ (execute_safe r d hf hg).output) ?_
  refine Nat.le_trans (Nat.mul_le_mul_right _ count) ?_
  rw [← Nat.pow_mul,← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold exponent
  rw [Nat.mul_assoc 7,Nat.mul_assoc 6]
  omega

theorem divisor_bound (r d w : Nat) {j : Nat} (hj : j ≤ d) :
    ((scale (degree r))^j).natAbs ≤ 2^exponent r d w := by
  have sc : (scale (degree r)).natAbs ≤ 2^widthConstant r :=
    Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
      (Nat.pow_le_pow_right (by decide) (Nat.le_max_right ..))
  rw [Int.natAbs_pow]
  refine Nat.le_trans (Nat.pow_le_pow_left sc j) ?_
  rw [←Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.mul_le_mul_left (widthConstant r) hj
  unfold exponent
  rw [Nat.mul_assoc 7]
  omega

theorem output_bound (pos : 0 < Q) (h : Q ≤ r^d) {f g : Fin Q → Int}
    (hf : ∀ i, (f i).natAbs ≤ 2^w) (hg : ∀ i, (g i).natAbs ≤ 2^w) (k : Fin Q) :
    ((convolve r d pos f g)[k.val]).natAbs ≤ 2^exponent r d w := by
  have bound : ((scatter pos (transformed r d f g).1)[k.val]).natAbs ≤ 2^exponent r d w :=
    scatter_bound pos hf hg (.refl _) k
  rw [scatter_exact pos h,Int.natAbs_mul] at bound
  rw [convolve_correct pos h]
  have nz : (scale (degree r))^d ≠ 0 := Int.ne_of_gt (Int.pow_pos (scale_pos _))
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr nz)) bound

end MSSC.Cyclic
