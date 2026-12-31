import MSSC.ReplaySheet

/-! The local tensor charge and the number of calls do not change on
a retry. The new labels form a sublist, so the file and the aggregate
time bound can only shrink. -/
namespace MSSC.RAM.Flow.ReplayK
open Covering Covering.Bundle Mixed Cells SpliceK ArchiveK LetterK MosaicK
open PanelK PanelK.Design

variable {n s r w K J i N digit : Nat} {L : Spec s r} {R : Cut n → Int}

section Sheet
variable (U : Sheet n i K w L) (t : Trial R)
    (nd : (U.family.parts.map fieldTag).Nodup)
    (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K N w digit)
    (ps : List (Part n))

theorem size_updated :
    size (updateSheet U t nd) Z (ps.map (updatedPart t)) ≤ size U Z ps := by
  have stream := stream_updated U t nd Z
  have keys := keyCount_updated ps t
  rw [size,size,jobs_updated,List.length_map]
  omega

theorem size_exact (parts : U.family.parts = ps) :
    size (updateSheet U t nd) Z (ps.map (updatedPart t)) + 6*keyCount ps =
      size U Z ps + 6*keyCount (ps.map (updatedPart t)) := by
  have stream := stream_exact U t nd Z
  rw [parts] at stream
  rw [size,size,jobs_updated,List.length_map]
  omega

theorem price_updated (β J cap t₀ : Nat) :
    ChunkK.price (updateSheet U t nd) Z (ps.map (updatedPart t)) β J cap t₀ ≤
      ChunkK.price U Z ps β J cap t₀ := by
  have stream := stream_updated U t nd Z
  have keys := keyCount_updated ps t
  have active_le : (active (ps.map (updatedPart t))).length ≤ (active ps).length := by
    rwa [← keyCount_eq,← keyCount_eq]
  have budget := budget_updated ps t i (AxisK.digits n β (ScoreK.trialBits n β J)) t₀
    (quotaFor ps J cap i)
  simp only [ChunkK.price,charge_updated,jobs_updated,List.length_map,quotaFor_updated]
  omega

end Sheet

variable (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K N w digit)
    (sheets : (i : Nat) → i < J → Sheet n i K w L)
    (ps : List (Part n)) (t : Trial R)
    (sep : ∀ i, ∀ hi : i < J, ((sheets i hi).family.parts.map fieldTag).Nodup)

theorem extent_updated :
    extent Z (updateSheets sheets t sep) (ps.map (updatedPart t)) ≤ extent Z sheets ps := by
  unfold extent
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_left
  induction List.finRange J with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (size_updated (sheets i.val i.isLt) t (sep _ _) Z ps) ih

theorem cost_updated (β cap t₀ : Nat) :
    cost Z (updateSheets sheets t sep) (ps.map (updatedPart t)) β cap t₀ ≤
      cost Z sheets ps β cap t₀ := by
  apply cost_le
  intro i hi
  exact Nat.le_trans (price_updated (sheets i hi) t (sep i hi) Z ps β J cap t₀)
    (price_le_cost Z sheets ps β cap t₀ i hi)

end MSSC.RAM.Flow.ReplayK
