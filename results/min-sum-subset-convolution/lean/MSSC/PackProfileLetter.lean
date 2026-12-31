import MSSC.PackLetterTable
import MSSC.PackProfileCover

/-! The same local choices certify both the record costs and a
normalized matrix kernel. No action or rank plan is a user parameter. -/
namespace MSSC.Edition2.Profile.Sample
noncomputable section
open Covering Covering.Quota RAM.Flow.MosaicK
variable {D : Design} (s : Sample D)

def front := Rows.form s.z1 s.z2 s.z3
def back := Rows.form s.x1 s.x2 0
def cuts := splitCover [s.front,s.back]
def table := s.localZone.spec s.r s.front s.back s.saved

theorem local_length : s.front.length+s.back.length = s.h1+s.h2+s.z3 := by
  have h : s.kind.Perm (s.front ++ s.back) := letter_split D s.N
  rw [← List.length_append,← h.length_eq,kind,letterType,Rows.form_length]
  rfl

theorem cut_cost : s.cuts.length * (s.left*s.right) ≤ (4*s.L+2)*s.letter := by
  have h : s.kind.Perm [s.front,s.back].flatten := by
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
    exact letter_split D s.N
  have l : s.kind.length = s.h1+s.h2+s.z3 := Rows.form_length ..
  have eq : classCount s.kind = s.letter := Rows.form_cost ..
  have p : partCount [s.front,s.back] = s.left*s.right := by
    rw [partCount,partCount,partCount,Nat.mul_one,front,back,Rows.form_cost,Rows.form_suffix]
    rfl
  have e := split_ratio [s.front,s.back] (n:=s.L)
    (by rw [← h.length_eq,l]; exact Nat.le_of_lt s.width_room.2.2.2)
  rw [p,← classCount_perm h,eq] at e
  exact e

theorem cut_bound {c : ℕ} (hc : 2 ≤ c) : (s.cuts.length:ℝ) ≤ s.Q*s.factorPoly c := by
  have a := s.left_pos
  have b := s.right_pos
  have h : 4*s.L+2 ≤ s.factorPoly c := by
    apply Nat.le_trans _ (Nat.pow_le_pow_right (show 0 < s.L+2 by omega) hc)
    nlinarith
  have t := s.cut_cost.trans (Nat.mul_le_mul_right s.letter h)
  rw [Q,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (s.letter:ℝ)]
  exact_mod_cast t

theorem table_rows : ways (s.front.length+s.back.length) (s.front.count 0+s.back.count 0) =
    s.rowCount := by
  rw [s.local_length,front,back,Rows.form_zero,Rows.form_zero,rowCount,subsets,Nat.add_assoc]
  unfold h1 Recipe.h1
  rw [Nat.mul_add]
  rfl

theorem table_columns : ways s.front.length (s.front.count 1) *
    2^(s.front.length-s.front.count 1) = s.scanCount := by
  rw [front,Rows.form_length,Rows.form_one,scanCount,subsets,
    show s.z1+s.z2+s.z3 = s.z2+(s.z1+s.z3) by omega,Nat.add_sub_cancel_left]

theorem col_budget {c : ℕ} (hc : 2 ≤ c) (localC : s.localChecks c) :
    s.cuts.length*s.scanCount ≤ 2^(s.r+s.omegaWidth) := by
  have h := mul_le_mul_of_nonneg_left (s.cut_bound hc) (show 0 ≤ (s.scanCount:ℝ) by positivity)
  rw [← mul_assoc,mul_comm _ (s.cuts.length:ℝ)] at h
  exact_mod_cast h.trans localC.2.2.2.1.le

theorem kernel {c : ℕ} (hc : 2 ≤ c) (localC : s.localChecks c)
    (w digit : ℕ) (positive : 0 < digit) :
    let L := s.table
    ∃ K, ∃ E : ScaledEngine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length)
      (s.front.length+s.back.length) s.cuts.length K (2^s.phi) w digit,
      E.T = L.T ∧ E.δ = L.h-L.q := by
  obtain ⟨x,y,z,slack,col,_,inner⟩ := s.rectangle_dims
  apply s.localZone.table s.r s.front s.back _ _ x y z s.rectangle slack col inner _ _ w digit positive
  · rw [back,Rows.form_two]
  · rw [front,back,Rows.form_length,Rows.form_length,Nat.add_zero]
    exact s.width_room.2.2.1.le
  · rw [s.table_rows]
    exact (Nat.le_mul_of_pos_right _ (s.factor_pos c)).trans localC.2.2.2.2.le
  · rw [s.table_columns]
    exact s.col_budget hc localC

end
end MSSC.Edition2.Profile.Sample
