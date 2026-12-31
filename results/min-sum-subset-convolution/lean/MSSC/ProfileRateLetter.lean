import MSSC.ProfileRateFinite

/-! Logarithms within a single letter. Here the error is logarithmic
in the fixed letter size, even when there are no copies in the input. -/
namespace MSSC.Edition2.Profile
noncomputable section
open Mass
variable {D : Design}

namespace Sample
variable (s : Sample D)

def rowCount := subsets s.h1 (s.h2+s.z3)
def scanCount := subsets s.z2 (s.z1+s.z3) * 2^(s.z1+s.z3)
def omegaWidth := s.N*(recipe D).omega
def xiWidth := s.N*(recipe D).xi

theorem row_pos : 0 < s.rowCount := subsets_pos ..
theorem scan_pos : 0 < s.scanCount := Nat.mul_pos (subsets_pos ..) (Nat.two_pow_pos _)

private theorem triple_log {x y z : ℕ} (h : x+y+z ≤ scale) :
    |lg (triples (s.N*x) (s.N*y) (s.N*z)) - s.N*(Formula.ent x y z).val| ≤
      4*bill s.L := by
  have t : s.N*x+s.N*y+s.N*z ≤ s.L := by
    rw [← mul_add,← mul_add]
    exact Nat.mul_le_mul_left _ h
  simpa only [Nat.cast_mul,H_scale,Formula.val_ent] using triples_gap t

private theorem single_log {x y z : ℕ} (h : x+y+z ≤ scale) :
    |lg (subsets (s.N*x) (s.N*y+s.N*z)) - s.N*(Formula.ent x (y+z) 0).val| ≤
      2*bill s.L := by
  have t : s.N*x+(s.N*y+s.N*z) ≤ s.L := by
    rw [← add_assoc,← mul_add,← mul_add]
    exact Nat.mul_le_mul_left _ h
  have e := subsets_gap t
  have eq : H ((s.N:ℝ)*x) (s.N*((y:ℝ)+z)) 0 = s.N*H x ((y:ℝ)+z) 0 := by
    simpa only [mul_zero] using H_scale s.N x ((y:ℝ)+z) 0
  simpa only [Nat.cast_add,Nat.cast_mul,← mul_add,eq,Formula.val_ent,Nat.cast_zero] using e

include s in
theorem local_head : (recipe D).h1 + (recipe D).h2 + (recipe D).z3 ≤ scale := by
  have t := s.hlen
  unfold Recipe.sumH Recipe.sumZ Recipe.sumX at t
  unfold Recipe.h1 Recipe.h2
  omega

include s in
theorem local_body : (recipe D).z1+(recipe D).z2+(recipe D).z3 ≤ scale :=
  le_trans (Nat.le_add_right ..) s.hlen.le

theorem log_left :
    |lg s.left - s.N*(recipe D).HZ.val| ≤ 4*bill s.L := s.triple_log s.local_body

theorem log_letter :
    |lg s.letter - s.N*(recipe D).HH.val| ≤ 4*bill s.L := s.triple_log s.local_head

theorem log_right :
    |lg s.right - s.N*(recipe D).HX.val| ≤ 4*bill s.L := by
  have h : (recipe D).x1+(recipe D).x2+0 ≤ scale :=
    le_trans (Nat.le_add_left ..) s.hlen.le
  simpa only [Nat.mul_zero,triples_zero,right,x1,x2,Recipe.HX] using s.triple_log h

theorem log_Q :
    |lg s.Q - s.N*(recipe D).Q.val| ≤ 12*bill s.L := by
  have a : (0:ℝ) < s.letter := Nat.cast_pos.mpr s.letter_pos
  have b : (0:ℝ) < s.left := Nat.cast_pos.mpr s.left_pos
  have c : (0:ℝ) < s.right := Nat.cast_pos.mpr s.right_pos
  have h := abs_le.mp s.log_left
  have e := abs_le.mp s.log_letter
  have g := abs_le.mp s.log_right
  rw [Q,lg_div a (mul_pos b c),lg_mul b c,Recipe.Q,Formula.val_sub,Formula.val_sub,abs_le]
  constructor <;> linarith only [h.1,h.2,e.1,e.2,g.1,g.2]

theorem log_scan :
    |lg s.scanCount - s.N*(recipe D).D1.val| ≤ 2*bill s.L := by
  have e := s.single_log (x:=(recipe D).z2) (y:=(recipe D).z1) (z:=(recipe D).z3)
    (by rw [add_comm (recipe D).z2]; exact s.local_body)
  rw [scanCount,lg_product (subsets_pos ..) (Nat.two_pow_pos _),Nat.cast_pow,
    Nat.cast_ofNat,lg_pow,Recipe.D1,Formula.val_add,Formula.val_int,mul_add,add_sub_add_comm]
  have z : (↑(s.z1+s.z3):ℝ) = s.N * (↑((recipe D).z1+(recipe D).z3):ℝ) := by
    rw [z1,z3,← mul_add,Nat.cast_mul]
  rw [z,sub_self,add_zero]
  exact e

theorem log_row :
    |lg s.rowCount - s.N*(recipe D).firstRow.val| ≤ 2*bill s.L :=
  s.single_log s.local_head

end Sample

theorem fixed_gap {x y : ℝ} (h : x < y) (c : ℕ) :
    ∃ m : ℕ, ∀ s : Sample D, m ≤ s.N →
      s.N*x + (c+14:ℝ)*bill s.L < s.N*y := by
  have a : (0:ℝ) < scale := Nat.cast_pos.mpr scale_pos
  have b : 0 < (y-x)/(scale:ℝ) := div_pos (sub_pos.mpr h) a
  obtain ⟨m,hm⟩ := bill_sublinear (by positivity : (0:ℝ) ≤ (c:ℝ)+14) b
  refine ⟨m,fun s hs => ?_⟩
  have t := hm s.L (hs.trans s.Lge)
  rw [Sample.L,Nat.cast_mul,mul_comm (s.N:ℝ),← mul_assoc,div_mul_cancel₀ _ a.ne'] at t
  unfold Sample.L
  linarith only [t]

end
end MSSC.Edition2.Profile
