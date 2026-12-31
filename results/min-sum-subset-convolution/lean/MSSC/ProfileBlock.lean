import MSSC.OuterParts
import MSSC.Profile

/-!
The fixed profile of the mixed-block construction. All eight-place
decimals are scaled by 10^15. Lengths and colour totals are computed
from the three counts, without expanding a block into a word.
-/
namespace MSSC.Covering

def profileZ (i : Tint) : Nat :=
  (match i with | 0 => 9778338 | 1 => 13284396 | 2 => 18878667) * 10^7

def profileX (i : Tint) : Nat :=
  (match i with | 0 => 8595350 | 1 => 5830695 | 2 => 0) * 10^7

def profileAddressBits : Nat := 13428149 * 10^7
def profileRowBits : Nat := 7543833 * 10^7

theorem profile_bits :
    profileAddressBits * 10^8 = 13428149 * Profile.scale ∧
    profileRowBits * 10^8 = 7543833 * Profile.scale ∧
    Profile.budgetBits * 10^8 = 85348054 * Profile.scale :=
  ⟨by decide +kernel, by decide +kernel, Profile.budgetChecked⟩

/-- Defer construction of the two words until a block is requested.
The optional argument keeps the words out of module initialization. -/
@[never_extract] def profileBlock (_u : Unit := ()) : Shape :=
  [regionWord profileZ, regionWord profileX]

theorem profileBlock_parts : profileBlock.length = 2 := rfl

private theorem region_length (c : Tint → Nat) :
    (regionWord c).length = c 0 + c 1 + c 2 := by
  rw [← count_total, regionWord_count, regionWord_count, regionWord_count]

theorem profileZ_length : (regionWord profileZ).length = 41941401 * 10^7 :=
  (region_length profileZ).trans (by decide +kernel)

theorem profileX_length : (regionWord profileX).length = 14426045 * 10^7 :=
  (region_length profileX).trans (by decide +kernel)

theorem profileBlock_count (i : Tint) :
    profileBlock.flatten.count i = profileZ i + profileX i := by
  simp only [profileBlock, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.count_append, regionWord_count]

theorem profileBlock_counts :
    profileBlock.flatten.count 0 = 18373688 * 10^7 ∧
    profileBlock.flatten.count 1 = 19115091 * 10^7 ∧
    profileBlock.flatten.count 2 = 18878667 * 10^7 := by
  simp only [profileBlock_count]
  decide +kernel

theorem profileBlock_length : profileBlock.flatten.length = 56367446 * 10^7 := by
  simp only [profileBlock, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.length_append, profileZ_length, profileX_length]

theorem profileBlock_scaled :
    profileBlock.flatten.length * 10^8 = 56367446 * Profile.scale := by
  rw [profileBlock_length]
  decide +kernel

/-- At zero multiplicity this evaluates directly to the empty shape. -/
def profileMixed : Nat → Shape
  | 0 => []
  | b+1 => fine profileBlock (b+1)

theorem profileMixed_eq (b : Nat) : profileMixed b = fine profileBlock b := by
  cases b <;> rfl

theorem profileMixed_count (b : Nat) (i : Tint) :
    (profileMixed b).flatten.count i = b * (profileZ i + profileX i) := by
  rw [profileMixed_eq, fine_count, profileBlock_count]

theorem profileMixed_length (b : Nat) :
    (profileMixed b).flatten.length = b * (56367446 * 10^7) := by
  rw [profileMixed_eq, fine_flat, coarse_length, profileBlock_length]

theorem profileMixed_bound {b n : Nat} (h : b * Profile.scale ≤ n) :
    100 * (profileMixed b).flatten.length ≤ 57 * n := by
  rw [profileMixed_length]
  unfold Profile.scale at h
  omega

private theorem ternary_scan {m n : Nat} (h : 100 * m ≤ 57 * n) : 3^m ≤ 2^n := by
  apply (Nat.pow_le_pow_iff_left (by decide : (100 : Nat) ≠ 0)).mp
  rw [← Nat.pow_mul, Nat.mul_comm m, ← Nat.pow_mul, Nat.mul_comm n]
  apply Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 3) h)
  rw [Nat.pow_mul, Nat.pow_mul]
  exact Nat.pow_le_pow_left (by decide +kernel : 3^57 ≤ 2^100) n

theorem profileMixed_scan {b n : Nat} (h : b * Profile.scale ≤ n) :
    3^(profileMixed b).flatten.length ≤ 2^n :=
  ternary_scan (profileMixed_bound h)

theorem profileMixed_classCount {b n : Nat} (h : b * Profile.scale ≤ n) :
    classCount (profileMixed b).flatten ≤ 2^n :=
  Nat.le_trans (classCount_le_three _) (profileMixed_scan h)

#guard profileMixed 0 == []

end MSSC.Covering
