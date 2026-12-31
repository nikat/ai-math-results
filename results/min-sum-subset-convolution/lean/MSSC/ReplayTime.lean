import MSSC.ReplaySpace

/-! The work allowance for selecting a new product never increases.
This includes the RAM work of loading the new tape. -/
namespace MSSC.RAM.Flow.ReplayK
open ArchiveK SpliceK
open Covering Covering.Bundle ExactFilter Mixed LetterK MosaicK PanelK PanelK.Design
open RingK FoldK FuseK ScoreK BundleK

variable {n s r w K N digit β k cap J H W T t₀ d cut floor x b dir e i : Nat}
    {L : Spec s r} {ps : List (Part n)} {ρ : Roles} {f g h : Table n}
    {A : MountK.Plan n} {G : Part n → Nat} {v : Mem}
    (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K N w digit)
    (sheets : (i : Nat) → i < J → Sheet n i K w L)

variable (ps : List (Part n)) {R : Cut n → Int} (t : MSSC.Cells.Trial R)
    (sep : ∀ i, ∀ hi : i < J, ((sheets i hi).family.parts.map fieldTag).Nodup)

local notation "ps₁" => ps.map (updatedPart t)
local notation "u₁" => updateSheets sheets t sep

theorem round_mono (n β J B cap : Nat) {T V : Nat} (le : T ≤ V) :
    roundCost n β J B cap T ≤ roundCost n β J B cap V := by
  unfold roundCost Exact.filterCost Exact.stageCost ScoreK.price
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  apply Nat.add_le_add_right
  exact Nat.add_le_add le (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.add_le_add_right le _) _))

theorem steps_updated (β cap : Nat) :
    steps Z u₁ ps₁ β cap ≤ steps Z sheets ps β cap :=
  Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (length_updated Z sheets ps t sep)) _) (round_mono _ _ _ _ _
      (cost_updated Z sheets ps t sep β cap n))

end MSSC.RAM.Flow.ReplayK
