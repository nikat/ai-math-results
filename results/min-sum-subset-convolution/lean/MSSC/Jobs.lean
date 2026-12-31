import MSSC.TaskPlan

/-!
One job fixes the outer order and the partition of the mixed positions
into blocks. The local split orders vary inside the job. Concatenating
jobs preserves the exact cell sequence, including repeated cells.
-/
namespace MSSC.Covering
open Mixed Cells

def jobsFor (n : Nat) (q : List Tint) (a : TaskPlan (orderedType q)) :
    List (Groups (Cut n)) :=
  (peakOrders (regions a.outer a.suffix a.block a.copies) (orderedType q).length).flatMap fun p =>
    (splitCover (coarse a.block a.copies)).map fun d =>
      (tuples (splitCover a.block) a.copies).flatMap fun ds =>
        (pairedCells a.shape).map fun c =>
          c.map (restore n (sortRoles q) (refineOrder (a.outer.length + a.suffix.length) p
            (stitch a.block.flatten.length ds d)))

private theorem flatten_jobs {α β : Type} (xs : List α) (f : α → List (List β)) :
    (xs.flatMap f).flatten = xs.flatMap (fun x => (f x).flatten) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,List.flatten_append,ih,List.flatMap_cons]

theorem jobsFor_flatten (n : Nat) (q : List Tint) (a : TaskPlan (orderedType q)) :
    (jobsFor n q a).flatten = orderedCells n q a.layout := by
  simp only [jobsFor,flatten_jobs,←List.flatMap_def,orderedCells,TaskPlan.layout,
    twoStage,Family.refineLast,peakFamily,mixedFamily,mixedOrders,List.flatMap_assoc,List.flatMap_map]

def jobs (n : Nat) (p : Policy) : List (Groups (Cut n)) :=
  (histograms n).flatMap fun q => jobsFor n q (p (orderedType q))

theorem jobs_flatten (n : Nat) (p : Policy) :
    (jobs n p).flatten = (taskCover n p).groups := by
  simp only [jobs,flatten_jobs,jobsFor_flatten,taskCover,sortedCover,designOf]

theorem jobsFor_length (n : Nat) (q : List Tint) (a : TaskPlan (orderedType q)) :
    (jobsFor n q a).length =
      (peakOrders (regions a.outer a.suffix a.block a.copies) (orderedType q).length).length *
      (splitCover (coarse a.block a.copies)).length := by
  rw [jobsFor,map_product_length]

variable {n : Nat} {q : List Tint} {a : TaskPlan (orderedType q)} {j : Groups (Cut n)}

theorem job_length (hj : j ∈ jobsFor n q a) :
    j.length = (splitCover a.block).length ^ a.copies * numCells a.shape := by
  obtain ⟨p,_,k⟩ := List.mem_flatMap.mp hj
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp k
  rw [map_product_length,tuples_length,pairedCells_length]

theorem job_width (hj : j ∈ jobsFor n q a) {c : List (Cut n)} (hc : c ∈ j) :
    c.length = numCuts a.shape := by
  have h := List.mem_flatten.mpr (show ∃ z ∈ jobsFor n q a, c ∈ z from ⟨j,hj,hc⟩)
  rw [jobsFor_flatten] at h
  exact orderedCells_width h

theorem splitCover_pos (B : Shape) : 0 < (splitCover B).length := by
  obtain ⟨p,hp,_⟩ := (splitCover_spec B).1 _ (List.Perm.refl _)
  exact List.length_pos_of_mem hp

theorem numCells_pos (B : Shape) : 0 < numCells B := by
  have pos := partCount_pos B
  rw [←paired_factor] at pos
  exact Nat.pos_of_mul_pos_right pos

theorem job_pos (hj : j ∈ jobsFor n q a) : 0 < j.length := by
  rw [job_length hj]
  exact Nat.mul_pos (Nat.pow_pos (splitCover_pos _)) (numCells_pos _)

theorem job_maxCuts (hj : j ∈ jobsFor n q a) : Greedy.maxCuts j = numCuts a.shape := by
  unfold Greedy.maxCuts
  apply Nat.le_antisymm
  · apply (List.max_le_iff _).mpr
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Nat.zero_le _
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
      exact Nat.le_of_eq (job_width hj hc)
  · obtain ⟨c,hc⟩ := List.exists_mem_of_length_pos (job_pos hj)
    exact List.le_max_of_mem (List.mem_cons.mpr (.inr
      (List.mem_map.mpr ⟨c,hc,job_width hj hc⟩)))

end MSSC.Covering
