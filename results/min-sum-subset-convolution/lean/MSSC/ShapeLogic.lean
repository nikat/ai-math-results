import MSSC.ShapeBody
import MSSC.ShapeRules

/-! Decode the two accumulated test flags as the enable bits of
the left and right quota descriptions of a split. -/
namespace MSSC.RAM.Flow.ShapeK
open Covering Covering.Quota Covering.Tier

variable {n : Nat}

def desc (side : Bool) (C F : Index n) (ps : List (Part n)) (test : Part n → Nat)
    (D : Index n) (bad : Bool) :=
  layerParts C (bitsOf F) ps
    (if side then !(bad || ps.any (mismatch side C D test))
     else bad || ps.any (mismatch side C D test))

private theorem bits_mask (f : Fin n → Bool) : bitsOf (mask f) = f :=
  funext fun i => mask_bit _ i

variable (s : Plan n) (a : Mask.Addr s.D.bits) (g : Index n)

theorem left_flag :
    (!s.tp.any (mismatch true (leftB s.D a g) (leftA s.D a g) s.testQuota)) =
      leftEnabled s.D a g s.tp s.checks := by
  rw [Bool.eq_iff_iff,s.leftEnabled_testQuota]
  simp only [Bool.not_eq_true',List.any_eq_false,mismatch,violation,ite_true,decide_eq_true_eq]
  constructor
  · intro ok p hp
    have := ok p hp
    omega
  · intro ok p hp
    have := ok p hp
    omega

theorem right_flag :
    (decide ((leftA s.D a g).val ≠ 0) ||
      s.jp.any (mismatch false (rightA s.D a g) (rightTop s.D a g) (fun _ => 0))) =
      rightEnabled s.D a g s.jp := by
  rw [Bool.eq_iff_iff,← Bool.not_eq_false,← Bool.not_eq_false,
    rightDisabled_iff,disjoint_iff,leftA_val,Bool.or_eq_false_iff,List.any_eq_false]
  simp [mismatch,violation,Layer]

theorem desc_left :
    desc true (leftB s.D a g) (mask (leftFree s.D a g)) s.tp s.testQuota
      (leftA s.D a g) false = (s.left a g).parts := by
  rw [desc,bits_mask,ite_eq_left rfl,Bool.false_or,left_flag]
  rfl

theorem desc_right :
    desc false (rightA s.D a g) (mask (rightFree s.D a g)) s.jp (fun _ => 0)
      (rightTop s.D a g) (decide ((leftA s.D a g).val ≠ 0)) = (s.right a g).parts := by
  rw [desc,bits_mask,ite_eq_right Bool.false_ne_true,right_flag]
  rfl

private theorem fits_slices (f : List Tint → Nat) (small : ∀ q, f q ≤ q.length)
    (test : Part n → Nat) (bound : ∀ p, test p ≤ n+1) :
    ∀ p ∈ slices f n s.B s.order, Fits test p := by
  intro p hp
  have nd := slices_nd f s.hp s.len
  have positions : p.positions.Nodup := (List.pairwise_flatMap.mp nd).1 p hp
  exact ⟨Nat.le_trans (positions.length_le_of_subset (fun i _ => List.mem_finRange i))
    (Nat.le_of_eq List.length_finRange),parts_bound small (Nat.le_of_eq s.len) hp,bound p⟩

theorem fits_tp : ∀ p ∈ s.tp, Fits s.testQuota p :=
  fits_slices s _ (target_le s.r) _ s.testQuota_le

theorem fits_jp : ∀ p ∈ s.jp, Fits (fun _ => 0) p :=
  fits_slices s _ (second_le s.r) _ (fun _ => Nat.zero_le _)

private theorem span_slices (f : List Tint → Nat) :
    span (slices f n s.B s.order) = 3*s.B.length+n := by
  rw [span,(slices_perm f s.hp s.len).length_eq,List.length_finRange,slices,parts_length]

theorem span_tp : span s.tp = 3*s.B.length+n := span_slices s _

theorem span_jp : span s.jp = 3*s.B.length+n := span_slices s _

end MSSC.RAM.Flow.ShapeK
