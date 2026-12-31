import MSSC.ReplayOffset
import MSSC.ReplaySheetSize

/-! A retry reuses the same ambient memory and word allowance. The
expansion size for each stage depends only on the unchanged geometry. -/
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

theorem x_updated : Layout.x Z u₁ ps₁ ≤ Layout.x Z sheets ps :=
  Nat.add_le_add (Nat.add_le_add_right (b_updated Z sheets ps t sep) _)
    (extent_updated Z sheets ps t sep)

theorem length_updated : SpliceK.length Z u₁ ps₁ ≤ SpliceK.length Z sheets ps := by
  rw [SpliceK.length,SpliceK.length,overhead_updated]
  exact Nat.add_le_add_left (extent_updated Z sheets ps t sep) _

theorem input_updated : inputEnd Z u₁ ps₁ ≤ inputEnd Z sheets ps :=
  Nat.add_le_add (Nat.add_le_add_right (x_updated Z sheets ps t sep) _)
    (Nat.mul_le_mul_left _ (length_updated Z sheets ps t sep))

variable (β cap : Nat)

theorem last_updated (i : Nat) (hi : i < J) :
    SpliceK.last Z u₁ ps₁ β cap i hi ≤ SpliceK.last Z sheets ps β cap i hi := by
  have hx := x_updated Z sheets ps t sep
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right hx _) _) _) _

theorem peak_updated : peak Z u₁ ps₁ β cap ≤ peak Z sheets ps β cap := by
  apply (peak_le_iff ..).mpr
  exact ⟨Nat.le_trans (input_updated Z sheets ps t sep) (input_le ..),fun i hi =>
    Nat.le_trans (last_updated Z sheets ps t sep β cap i hi) (last_le Z sheets ps β cap i hi)⟩

theorem width_updated : SpliceK.width Z u₁ ps₁ β cap ≤ SpliceK.width Z sheets ps β cap := by
  have mono {a b : Nat} (le : a ≤ b) : a.log2 ≤ b.log2 := by
    by_cases zero : a = 0
    · simp [zero]
    exact Nat.le_of_lt_succ ((Nat.log2_lt zero).mpr (Nat.lt_of_le_of_lt le Nat.lt_log2_self))
  have := mono (peak_updated Z sheets ps t sep β cap)
  rw [SpliceK.width,SpliceK.width,List.length_map]
  omega

end MSSC.RAM.Flow.ReplayK
