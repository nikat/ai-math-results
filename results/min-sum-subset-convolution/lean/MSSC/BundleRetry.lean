import MSSC.BundleReady
import MSSC.BundleBounds
import MSSC.BundleSums

/-! A shared trial changes only the opening predicates. Each surviving
cell keeps its original cuts, and the full list of moving pools is
unchanged. Thus the next modulus can be computed on the updated parts. -/
namespace MSSC.Covering.Bundle
open Tier Mixed ExactFilter Cells

variable {n K J : Nat} {r : Roles} {R : Cut n → Int}
  (β k : Nat) (f g h : Table n) (ps : List (Part n))

theorem retries (ok : InRange β k h) (uniform : Uniform ps r K) (ne : ps ≠ []) (hj : 0 < J) :
    let ts := ExactFilter.trials (shiftedInputForm β f g k h r)
      (ready β k f g h ps ok uniform ne hj)
    (passes ts (active ps)).2 = [] ∧ finish ts (active ps) = (passes ts (active ps)).1 :=
  ExactFilter.complete _ _

def updatedPart (t : Trial R) (p : Part n) : Part n :=
  { p with opened := fun l => p.opened l && !good t (p.plan.cellCuts p.field l) }

theorem Part.pending_active (p : Part n) (t : Trial R) :
    pending t p.active = (updatedPart t p).active := by
  simp only [pending,Part.active,Plan.active,Plan.probes,Plan.cells,List.filter_map,
    List.map_map,List.filter_filter,Function.comp_def,Plan.cell,updatedPart,Bool.and_comm]

theorem pending_active (t : Trial R) :
    pending t (active ps) = active (ps.map (updatedPart t)) := by
  rw [pending,active,List.filter_flatMap,active,List.flatMap_map]
  exact congrArg (fun u => ps.flatMap u) (funext fun p => p.pending_active t)

theorem updated_half (t : Trial R) (bound : 2 * falseHits t (active ps) ≤ (active ps).length) :
    2 * (active (ps.map (updatedPart t))).length ≤ (active ps).length := by
  rw [← pending_active]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (open_le_falseHits t _)) bound

theorem Uniform.updated {ps : List (Part n)} (uniform : Uniform ps r K) (t : Trial R) :
    Uniform (ps.map (updatedPart t)) r K := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  exact uniform x hx

theorem Part.pool_updated (p : Part n) (t : Trial R) (i : Nat) :
    (updatedPart t p).pool β k f g h i = p.pool β k f g h i := by
  simp only [Part.pool,Plan.pool,Readout.moving,Plan.probes,Plan.cells,List.flatMap_map,
    ProbeCell.extras,Plan.cell,updatedPart]

theorem pool_updated (t : Trial R) (i : Nat) :
    pool β k f g h (ps.map (updatedPart t)) i = pool β k f g h ps i := by
  simp only [pool,List.flatMap_map,Part.pool_updated]

theorem movers_updated (t : Trial R) (J : Nat) :
    movers β k f g h (ps.map (updatedPart t)) J = movers β k f g h ps J := by
  rw [movers,movers]
  exact List.map_congr_left fun i _ => pool_updated β k f g h ps t i

def remaining (ts : List (Trial R)) :=
  ts.foldl (fun xs t => xs.map (updatedPart t)) ps

theorem remaining_length (ts : List (Trial R)) :
    (remaining ps ts).length = ps.length := by
  induction ts generalizing ps with
  | nil => rfl
  | cons t ts ih => exact (ih (ps.map (updatedPart t))).trans (List.length_map _)

theorem remaining_active (ts : List (Trial R)) :
    (passes ts (active ps)).2 = active (remaining ps ts) := by
  induction ts generalizing ps with
  | nil => rfl
  | cons t ts ih =>
    rw [passes,pending_active]
    exact ih _

theorem Uniform.remaining {ps : List (Part n)} (uniform : Uniform ps r K) (ts : List (Trial R)) :
    Uniform (Bundle.remaining ps ts) r K := by
  induction ts generalizing ps with
  | nil => exact uniform
  | cons t ts ih => exact ih (uniform.updated t)

theorem movers_remaining (ts : List (Trial R)) (J : Nat) :
    movers β k f g h (remaining ps ts) J = movers β k f g h ps J := by
  induction ts generalizing ps with
  | nil => rfl
  | cons t ts ih =>
    exact (ih (ps.map (updatedPart t))).trans (movers_updated β k f g h ps t J)

/-- Recompute the factors from the currently open parts at each step. -/
def retryParts (r : Roles) (K J : Nat) :
    List (Part n) → Nat → List (Trial (residual β f g k h))
  | _, 0 => []
  | qs, l+1 =>
    let t := ExactFilter.trial (residual β f g k h) (factors β k f g h qs r K J).prod
    t :: retryParts r K J (qs.map (updatedPart t)) l

private theorem retry_congr {B : Nat} {xs ys : List Joint.Pool} {cs ds : Groups (Cut n)}
    (w : Form R) (left : ExactFilter.Ready R B K J xs cs)
    (right : ExactFilter.Ready R B K J ys ds) (m : Nat) (same : xs = ys) (act : cs = ds) :
    ExactFilter.retry w left m = ExactFilter.retry w right m := by
  subst ys ds
  rfl

theorem retryParts_eq (ok : InRange β k h) (uniform : Uniform ps r K) (ne : ps ≠ [])
    (hj : 0 < J) (l : Nat) :
    retryParts β k f g h r K J ps l = ExactFilter.retry (shiftedInputForm β f g k h r)
      (ready β k f g h ps ok uniform ne hj) l := by
  induction l generalizing ps with
  | zero => rfl
  | succ l ih =>
    let w := shiftedInputForm β f g k h r
    let rd := ready β k f g h ps ok uniform ne hj
    let t := ExactFilter.round w rd
    let qs := ps.map (updatedPart t)
    have nz : qs ≠ [] := fun e => ne (List.map_eq_nil_iff.mp e)
    change t :: retryParts β k f g h r K J qs l = t :: ExactFilter.retry w (rd.pending t) l
    apply congrArg (List.cons t)
    exact (ih qs (uniform.updated t) nz).trans
      (retry_congr w _ _ l (movers_updated β k f g h ps t J) (pending_active ps t).symm)

theorem retryParts_budget (ok : InRange β k h) (uniform : Uniform ps r K) (ne : ps ≠ [])
    (hj : 0 < J) (l : Nat) :
    let ts := retryParts β k f g h r K J ps l
    Budget ts (active ps) ∧ ts.length = l ∧
      2^l * (active (remaining ps ts)).length ≤ (active ps).length := by
  dsimp only
  rw [← remaining_active,retryParts_eq β k f g h ps ok uniform ne hj]
  obtain ⟨budget,len⟩ := ExactFilter.retry_budget (shiftedInputForm β f g k h r)
    (ready β k f g h ps ok uniform ne hj) l
  have small := Cells.remaining budget
  rw [len] at small
  exact ⟨budget,len,small⟩

theorem retryParts_complete (ok : InRange β k h) (uniform : Uniform ps r K) (ne : ps ≠ [])
    (hj : 0 < J) :
    let ts := retryParts β k f g h r K J ps ((active ps).length.log2+1)
    active (remaining ps ts) = [] ∧ finish ts (active ps) = (passes ts (active ps)).1 := by
  dsimp only
  rw [← remaining_active,retryParts_eq β k f g h ps ok uniform ne hj]
  exact retries β k f g h ps ok uniform ne hj

end MSSC.Covering.Bundle
