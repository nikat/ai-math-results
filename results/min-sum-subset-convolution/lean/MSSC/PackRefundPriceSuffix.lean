import MSSC.PackRefundPriceCounts
import MSSC.PackRefundPriceCover

/-! The suffix list on the left can be counted in either order.
Including the letter cuts gives exactly the full cut factor K. -/
namespace MSSC.Edition2.Profile.Sample
noncomputable section
open Covering.Quota Masks
variable {D : Design} (s : Sample D)

theorem refund_suffix :
    ways s.d s.Y * ways (s.d-s.Y) s.X * s.sheet.cuts^s.b = s.S*s.K := by
  rw [s.cuts_eq,K,S,subsets,subsets,← Nat.mul_assoc]
  apply congrArg (· * s.right^s.b)
  simp only [ways_eq_choose,d]
  have hy : s.Y ≤ s.X+s.Y := Nat.le_add_left ..
  have h := Nat.choose_symm hy
  rw [Nat.add_sub_cancel_right] at h
  rw [h,Nat.choose_mul hy,Nat.add_sub_cancel_right]

theorem refund_front : s.m + s.front.length*s.b = s.mp := by
  rw [mp,front,Rows.form_length,Nat.mul_comm s.b]

theorem refund_power : ((5:ℝ)/2)^s.m * ((5/2)^s.localZone.n)^s.b = (5/2)^s.mp := by
  rw [← pow_mul,← pow_add,mp,Nat.mul_comm s.b]
  rfl

theorem refund_right_suffix :
    ways s.d s.Y * s.sheet.cuts^s.b ≤ 2^s.d * s.right^s.b := by
  rw [s.cuts_eq]
  exact Nat.mul_le_mul_right _ (ways_le ..)

theorem refund_reorder (x : ℕ) :
    x * s.cuts.length^s.b * ways s.d s.Y * ways (s.d-s.Y) s.X * s.sheet.cuts^s.b =
      (x * s.cuts.length^s.b) * (s.S*s.K) := by
  rw [← s.refund_suffix]
  simp only [Nat.mul_assoc]

theorem refund_keys (slots : List ℕ) (ok : (List.range s.n).Perm slots) (u : ℕ) :
    (s.pattern slots ok u).keys =
      (2^u-1)*s.cuts.length^s.b*2^s.mp * (ways s.d s.Y * s.sheet.cuts^s.b) := by
  change (2^u-1)*s.cuts.length^s.b*2^(s.m+s.front.length*s.b)*
    ways s.d s.Y*s.sheet.cuts^s.b = _
  rw [s.refund_front,Nat.mul_assoc _ (ways s.d s.Y)]

end
end MSSC.Edition2.Profile.Sample
