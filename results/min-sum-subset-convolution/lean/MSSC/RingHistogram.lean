import MSSC.CyclicResidue
import MSSC.KronWidth

/-! Magnitude and bit bounds for signed histogram accumulators.
These include every prefix of the list being scattered. -/
namespace MSSC.Cyclic

variable {Q L w : Nat} {xs ys : List (Int × Int)}

theorem histogram_linear (pos : 0 < Q) {B : Nat}
    (weights : ∀ x ∈ xs, x.2.natAbs ≤ B) (i : Fin Q) :
    (histogram pos xs i).natAbs ≤ xs.length * B := by
  unfold histogram
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    refine Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add ?_ (ih ?_))
    · split
      · exact weights x List.mem_cons_self
      · simp
    · exact fun y hy => weights y (List.mem_cons_of_mem _ hy)

theorem histogram_bound (pos : 0 < Q) (length : xs.length ≤ 2^L)
    (weights : ∀ x ∈ xs, x.2.natAbs ≤ 2^w) (i : Fin Q) :
    (histogram pos xs i).natAbs ≤ 2^(L+w) := by
  rw [Nat.pow_add]
  exact Nat.le_trans (histogram_linear pos weights i) (Nat.mul_le_mul_right _ length)

theorem histogram_sublist_width (pos : 0 < Q) (length : xs.length ≤ 2^L)
    (weights : ∀ x ∈ xs, x.2.natAbs ≤ 2^w) (sub : ys.Sublist xs) (i : Fin Q) :
    (histogram pos ys i).natAbs.log2 + 2 ≤ L+w+2 :=
  Kron.width_of_pow (histogram_bound pos (Nat.le_trans sub.length_le length)
    (fun y hy => weights y (sub.subset hy)) i)

end MSSC.Cyclic
