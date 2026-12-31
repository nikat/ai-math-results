import MSSC.PackProfileRows
import MSSC.PackDenseSupply
import MSSC.PackFixedSparse

/-! From the certified rounded profile to a letter and an order
on exactly the original number of mask positions. -/
namespace MSSC.Edition2.Profile.Sample
noncomputable section
open Covering.Quota
variable {D : Design} (s : Sample D)

def sheet := Block.cover s.localZone s.r s.front s.back s.saved (Rows.form_length ..)

theorem format : s.sheet.Format := by
  constructor
  · change s.front.count 0 ≤ s.front.count 0 + s.back.count 0
    omega
  · change s.front.count 0 + s.back.count 0 - s.front.count 0 ≤ s.back.length
    rw [Nat.add_sub_cancel_left]
    exact List.count_le_length
  · change s.front.count 1 + s.back.count 1 =
      s.front.count 1 + (s.back.length-(s.front.count 0+s.back.count 0-s.front.count 0))
    rw [Nat.add_sub_cancel_left,back,Rows.form_length,Rows.form_zero,Rows.form_one]
    omega

theorem cell_cap : s.sheet.cells ≤ s.cuts.length*s.left := by
  change s.cuts.length * Masks.Cell.count s.front.length (s.front.count 0) (s.front.count 1) ≤ _
  rw [front,Rows.form_length,Rows.form_zero,Rows.form_one]
  exact Nat.mul_le_mul_left _ (Masks.Cell.count_bound ..)

theorem cuts_eq : s.sheet.cuts = s.right := by
  change ways s.back.length (s.front.count 0+s.back.count 0-s.front.count 0) = _
  rw [Nat.add_sub_cancel_left,back,Rows.form_zero,Rows.form_length,Nat.add_zero]
  rfl

theorem full_length :
    s.outerZone.n + (s.X+s.Y+s.W + (s.free + (s.front.length+s.back.length)*s.b)) = s.n := by
  change s.I+s.J+s.Z + (s.X+s.Y+s.W + (s.free + (s.front.length+s.back.length)*s.b)) = _
  rw [s.local_length,Nat.mul_comm,Nat.mul_add,Nat.mul_add,n]
  have h := s.sizes
  omega

def pattern (slots : List ℕ) (ok : (List.range s.n).Perm slots) (u : ℕ) :
    Dense.Pattern s.sheet :=
  ⟨s.outerZone,s.X,s.Y,s.W,s.free,s.b,s.code,u,⟨slots,by rw [s.full_length];exact ok⟩⟩

theorem pattern_length (slots : List ℕ) (ok : (List.range s.n).Perm slots) (u : ℕ) :
    (s.pattern slots ok u).n = s.n := s.full_length

def parcel (slots : List ℕ) (ok : (List.range s.n).Perm slots) (u j : ℕ)
    (small : j < 2^s.m) (weight : ones s.m j = s.J) (start : ℕ)
    (inside : start < (s.frame u j).chunks (s.b*s.saved)) :
    Dense.Parcel s.sheet :=
  ⟨s.pattern slots ok u,s.saved,rfl,j,small,weight,start,inside⟩

end
end MSSC.Edition2.Profile.Sample
