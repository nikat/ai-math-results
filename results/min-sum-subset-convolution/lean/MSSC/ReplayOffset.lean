import MSSC.ReplaySheet

/-! Reopening the unresolved cells can only move the directory and
the end of the stream reservation towards lower addresses. -/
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

private theorem max_mono {α : Type} (ls : List α) (f g : α → Nat)
    (le : ∀ i, f i ≤ g i) :
    (ls.map f).max?.getD 0 ≤ (ls.map g).max?.getD 0 := by
  cases hf : (ls.map f).max? with
  | none => exact Nat.zero_le _
  | some a =>
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.max?_eq_some_iff.mp hf).1
    have mem := List.mem_map_of_mem (f:=g) hi
    cases hg : (ls.map g).max? with
    | none => rw [List.max?_eq_none_iff.mp hg] at mem; contradiction
    | some b => exact Nat.le_trans (le i) ((List.max?_eq_some_iff.mp hg).2 _ mem)

theorem maxStream_updated :
    Layout.maxStream Z u₁ ≤ Layout.maxStream Z sheets :=
  max_mono (List.finRange J) (fun j => (u₁ j.val j.isLt).family.streamSize Z)
    (fun j => (sheets j.val j.isLt).family.streamSize Z)
    (fun j => stream_updated _ t (sep j.val j.isLt) Z)

theorem maxJobs_updated : Layout.maxJobs u₁ ≤ Layout.maxJobs sheets :=
  max_mono (List.finRange J) (fun j => ((u₁ j.val j.isLt).family.allTasks Series.emptyPorts).length)
    (fun j => ((sheets j.val j.isLt).family.allTasks Series.emptyPorts).length)
    (fun j => Nat.le_of_eq (jobs_updated _ t (sep j.val j.isLt)))

theorem dir_updated : Layout.dir Z u₁ ps₁ ≤ Layout.dir Z sheets ps :=
  Nat.add_le_add (bottom_updated ps t (Layout.d n) J) (maxStream_updated Z sheets t sep)

theorem b_updated : Layout.b Z u₁ ps₁ ≤ Layout.b Z sheets ps :=
  Nat.add_le_add (dir_updated Z sheets ps t sep)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (maxJobs_updated sheets t sep) _))

end MSSC.RAM.Flow.ReplayK
