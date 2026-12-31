import MSSC.SpliceSize
import MSSC.BundleRetry

/-! A retry changes the open cells but leaves the structural part of
each split untouched. Indexing splits by this structural data avoids
collisions even if several opening predicates become identically false. -/
namespace MSSC.RAM.Flow.SpliceK
open Covering Covering.Bundle Mixed Cells ArchiveK

variable {n : Nat} {R : Cut n → Int}

def staticPart (p : Part n) := (p.plan,p.field,p.maps)

def Separated (ps : List (Part n)) := (ps.map staticPart).Nodup

namespace Separated
variable {ps : List (Part n)}

theorem nodup (sep : Separated ps) : ps.Nodup := by
  unfold Separated List.Nodup at sep
  exact (List.pairwise_map.mp sep).imp (fun h eq => h (congrArg staticPart eq))

theorem updated (sep : Separated ps) (t : Trial R) : Separated (ps.map (updatedPart t)) := by
  rw [Separated,List.map_map]
  exact sep

theorem remaining (sep : Separated ps) (ts : List (Trial R)) :
    Separated (Bundle.remaining ps ts) := by
  induction ts generalizing ps with
  | nil => exact sep
  | cons t ts ih => exact ih (sep.updated t)

end Separated

variable (ps : List (Part n)) (t : Trial R) (ts : List (Trial R))

private theorem same_after {α : Type} (f : List (Part n) → α)
    (step : ∀ qs, ∀ u : Trial R, f (qs.map (updatedPart u)) = f qs) :
    f (Bundle.remaining ps ts) = f ps := by
  induction ts generalizing ps with
  | nil => rfl
  | cons u us ih => exact (ih (ps.map (updatedPart u))).trans (step ps u)

private theorem smaller_after (f : List (Part n) → Nat)
    (step : ∀ qs, ∀ u : Trial R, f (qs.map (updatedPart u)) ≤ f qs) :
    f (Bundle.remaining ps ts) ≤ f ps := by
  induction ts generalizing ps with
  | nil => exact Nat.le_refl _
  | cons u us ih => exact Nat.le_trans (ih (ps.map (updatedPart u))) (step ps u)

theorem keys_sublist (p : Part n) : (updatedPart t p).keys.Sublist p.keys := by
  have h : (updatedPart t p).keys =
      p.keys.filter (fun l => !good t (p.plan.cellCuts p.field l)) := by
    rw [Part.keys,Part.keys,PayK.labels,PayK.labels,List.filter_filter]
    simp only [updatedPart,Bool.and_comm]
  rw [h]
  exact List.filter_sublist

theorem keyCount_updated : keyCount (ps.map (updatedPart t)) ≤ keyCount ps := by
  rw [keyCount_eq,keyCount_eq,← pending_active]
  exact List.length_filter_le _ _

theorem keyCount_remaining : keyCount (Bundle.remaining ps ts) ≤ keyCount ps :=
  smaller_after ps ts keyCount keyCount_updated

theorem keyCount_half (bound : 2 * falseHits t (active ps) ≤ (active ps).length) :
    2 * keyCount (ps.map (updatedPart t)) ≤ keyCount ps := by
  rw [keyCount_eq,keyCount_eq]
  exact updated_half ps t bound

theorem overhead_updated (J : Nat) :
    overhead (ps.map (updatedPart t)) J = overhead ps J := by
  simp only [overhead,shapeCount,List.length_map,List.map_map]
  rfl

theorem overhead_remaining (J : Nat) :
    overhead (Bundle.remaining ps ts) J = overhead ps J :=
  same_after ps ts (fun qs => overhead qs J) (fun qs u => overhead_updated qs u J)

theorem movingCost_updated (β q i : Nat) :
    BundleK.movingCost (ps.map (updatedPart t)) β q i = BundleK.movingCost ps β q i := by
  simp only [BundleK.movingCost,List.length_map,List.map_map]
  rfl

theorem movingCost_remaining (β q i : Nat) :
    BundleK.movingCost (Bundle.remaining ps ts) β q i = BundleK.movingCost ps β q i :=
  same_after ps ts (fun qs => BundleK.movingCost qs β q i)
    (fun qs u => movingCost_updated qs u β q i)

theorem scanCosts_updated (i digits : Nat) :
    scanCosts (ps.map (updatedPart t)) i digits = scanCosts ps i digits := by
  rw [scanCosts,List.map_map]
  rfl

theorem scanCosts_remaining (i digits : Nat) :
    scanCosts (Bundle.remaining ps ts) i digits = scanCosts ps i digits :=
  same_after ps ts (fun qs => scanCosts qs i digits) (fun qs u => scanCosts_updated qs u i digits)

theorem volume_updated (i : Nat) : volume (ps.map (updatedPart t)) i = volume ps i := by
  let z : Table n := fun _ => 0
  rw [volume_eq 0 0 z z z,volume_eq 0 0 z z z,pool_updated]

theorem volume_remaining (i : Nat) : volume (Bundle.remaining ps ts) i = volume ps i :=
  same_after ps ts (fun qs => volume qs i) (fun qs u => volume_updated qs u i)

theorem quotaFor_updated (J cap i : Nat) :
    quotaFor (ps.map (updatedPart t)) J cap i = quotaFor ps J cap i := by
  rw [quotaFor,volume_updated]
  rfl

theorem quotaFor_remaining (J cap i : Nat) :
    quotaFor (Bundle.remaining ps ts) J cap i = quotaFor ps J cap i := by
  rw [quotaFor,volume_remaining]
  rfl

theorem budget_updated (i digits u B : Nat) :
    ChunkK.budget (ps.map (updatedPart t)) i digits u B ≤ ChunkK.budget ps i digits u B := by
  rw [ChunkK.budget,scanCosts_updated,List.length_map,ChunkK.budget]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.add_le_add_right (keyCount_updated ps t) _) _)) _) _

theorem budget_remaining (i digits u B : Nat) :
    ChunkK.budget (Bundle.remaining ps ts) i digits u B ≤ ChunkK.budget ps i digits u B :=
  smaller_after ps ts (fun qs => ChunkK.budget qs i digits u B)
    (fun qs v => budget_updated qs v i digits u B)

theorem space_updated (p : Part n) (J : Nat) :
    ChunkK.space J (updatedPart t p) ≤ ChunkK.space J p := by
  let q := updatedPart t p
  let f := fun i => PayK.reservedLimit n 0 (2^(q.maps i).bits) q.keys.length
    (ChunkK.storage n q.keys.length)
  change (((List.range J).map f).max?).getD 0 ≤ ChunkK.space J p
  cases h : ((List.range J).map f).max? with
  | none => exact Nat.zero_le _
  | some a =>
    obtain ⟨i,mem,hi⟩ := List.mem_map.mp (List.max?_eq_some_iff.mp h).1
    change a ≤ _
    rw [← hi]
    have bound := ChunkK.space_room J p 0 (List.mem_range.mp mem)
    rw [Nat.zero_add] at bound
    apply Nat.le_trans _ bound
    have le : q.keys.length ≤ p.keys.length := (keys_sublist t p).length_le
    unfold f PayK.reservedLimit PayK.payLimit ChunkK.storage
    rw [show q.maps = p.maps from rfl]
    omega

theorem space_sum_updated (J : Nat) :
    ((ps.map (updatedPart t)).map (ChunkK.space J)).sum ≤ (ps.map (ChunkK.space J)).sum := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (space_updated t p J) ih

theorem bottom_updated (d J : Nat) :
    bottom (ps.map (updatedPart t)) d J (ChunkK.space J) ≤
      bottom ps d J (ChunkK.space J) := by
  have bank : ((ps.map (updatedPart t)).map fun p => (bases p J).length) =
      (ps.map fun p => (bases p J).length) := by rw [List.map_map]; rfl
  have shapes : shapeCount (ps.map (updatedPart t)) = shapeCount ps := by
    rw [shapeCount,List.map_map]; rfl
  rw [bottom_eq,bottom_eq,bank,shapes,List.length_map]
  have := keyCount_updated ps t
  have := space_sum_updated ps t J
  omega

theorem bottom_remaining (d J : Nat) :
    bottom (Bundle.remaining ps ts) d J (ChunkK.space J) ≤
      bottom ps d J (ChunkK.space J) :=
  smaller_after ps ts (fun qs => bottom qs d J (ChunkK.space J))
    (fun qs u => bottom_updated qs u d J)

end MSSC.RAM.Flow.SpliceK
