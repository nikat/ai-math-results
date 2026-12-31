import MSSC.RadixLayout

/-!
The union sum is nonnegative even though the inverse transform uses
subtractions. To bound its magnitude we charge one bit per transform
stage and add the widths of the operands of the pointwise product.
-/
namespace MSSC.RAM.Flow.Radix
open Suffix Butterfly
variable {n : Nat}

theorem products_nonneg (β k : Nat) (f g : Table n) (s : Mask.Addr n) :
    0 ≤ (products β k f g).atMask s := by
  rw [products_at]
  refine (sum_support _ (fun a => (sum_support _ (fun c => ?_)).1)).1
  split
  · exact Int.le_of_lt (Int.pow_pos (radix_pos n))
  · exact Int.le_refl _

theorem products_small (β k : Nat) (f g : Table n) :
    Small (3*n+2*payload n k) (products β k f g) := by
  have forward (u : Table n) : Small (n+payload n k) (encoded β k u).zeta :=
    Kron.transform_bound _ Int.natAbs_add_le _ (encoded_small β k u)
  have pointwise := mul_small (forward f) (forward g)
  rw [show 3*n+2*payload n k = n+((n+payload n k)+(n+payload n k)) by omega]
  exact Kron.transform_bound _ Int.natAbs_sub_le _ pointwise

theorem digit_fit {W : Nat} (n k : Nat) (x : Int) (bits : 2*n+3 ≤ W) :
    0 ≤ digit n k x ∧ Data W (digit n k x) := by
  have lo : 0 ≤ digit n k x := Int.emod_nonneg _ (Int.ne_of_gt (radix_pos n))
  have hi : digit n k x < radix n := Int.emod_lt_of_pos _ (radix_pos n)
  rw [radix,show (2:Int)^(2*n+1) = ↑((2:Nat)^(2*n+1)) by simp] at hi
  have h : (digit n k x).natAbs ≤ 2^(2*n+1) := by omega
  exact ⟨lo,Nat.le_trans (Kron.width_of_pow h) bits⟩

end MSSC.RAM.Flow.Radix
