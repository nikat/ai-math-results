import MSSC.GlobalCover
import MSSC.CutCover

/-!
For any prescribed chunk sizes, find a largest product of local class
counts subject to the global colour totals. The scan enumerates histogram
arrays. The placement words occur only in the proof of the product bound.
-/
namespace MSSC.Covering

def eligibleArrays (w : List Tint) (ls : List Nat) : List Shape :=
  (arrays ls).filter fun qs => decide (canonical qs.flatten = canonical w)

theorem mem_eligibleArrays {w : List Tint} {ls : List Nat} {qs : Shape} :
    qs ∈ eligibleArrays w ls ↔ qs ∈ arrays ls ∧ qs.flatten.Perm w := by
  simp only [eligibleArrays, List.mem_filter, decide_eq_true_eq, canonical_eq_iff]

theorem eligibleArrays_nonempty {w : List Tint} {ls : List Nat} (h : ls.sum = w.length) :
    eligibleArrays w ls ≠ [] := by
  obtain ⟨qs,mem,arr⟩ := arrays_complete ls w h
  exact List.ne_nil_of_mem (mem_eligibleArrays.mpr ⟨mem, arr.flatten_perm.symm⟩)

/-- Maximize an integer score using the first array to break ties. -/
def peakArray (w : List Tint) (ls : List Nat) : Shape :=
  match eligibleArrays w ls with
  | [] => []
  | q :: tail => firstMax partCount q tail

theorem peakArray_max {w : List Tint} {ls : List Nat} (h : ls.sum = w.length) :
    peakArray w ls ∈ eligibleArrays w ls ∧
    ∀ qs ∈ eligibleArrays w ls, partCount qs ≤ partCount (peakArray w ls) := by
  unfold peakArray
  cases eq : eligibleArrays w ls with
  | nil => exact (eligibleArrays_nonempty h eq).elim
  | cons q tail => exact firstMax_spec partCount q tail

theorem placements_cover {w : List Tint} {ls : List Nat} (h : ls.sum = w.length) :
    typeWords w ⊆ (eligibleArrays w ls).flatMap placementWords := by
  intro v hv
  have p := mem_typeWords.mp hv
  obtain ⟨qs,mem,arr⟩ := arrays_complete ls v (h.trans p.length_eq.symm)
  have ok : qs ∈ eligibleArrays w ls :=
    mem_eligibleArrays.mpr ⟨mem,arr.flatten_perm.symm.trans p⟩
  exact List.mem_flatMap.mpr ⟨qs,ok,mem_placementWords.mpr arr⟩

private theorem placement_cap (ts : List Shape) (cap : Nat)
    (ok : ∀ qs ∈ ts, partCount qs ≤ cap) :
    (ts.flatMap placementWords).length ≤ ts.length * cap := by
  induction ts with
  | nil => simp
  | cons q ts ih =>
    rw [List.flatMap_cons, List.length_append, placementWords_length,
      List.length_cons, Nat.succ_mul, Nat.add_comm _ cap]
    exact Nat.add_le_add (ok q List.mem_cons_self) (ih (fun r hr => ok r (List.mem_cons_of_mem _ hr)))

theorem peakArray_bound {w : List Tint} {ls : List Nat} (h : ls.sum = w.length) :
    classCount w ≤ (eligibleArrays w ls).length * partCount (peakArray w ls) := by
  rw [classCount_eq]
  exact Nat.le_trans ((nodup_typeWords w).length_le_of_subset (placements_cover h))
    (placement_cap _ _ (peakArray_max h).2)

theorem peakArray_spec {w : List Tint} {ls : List Nat} (h : ls.sum = w.length) :
    (peakArray w ls).map List.length = ls ∧
    (peakArray w ls).flatten.Perm w ∧
    classCount w ≤ (arrays ls).length * partCount (peakArray w ls) := by
  obtain ⟨mem,perm⟩ := mem_eligibleArrays.mp (peakArray_max h).1
  exact ⟨arrays_sizes mem,perm,Nat.le_trans (peakArray_bound h)
    (Nat.mul_le_mul_right _ (List.length_filter_le _ _))⟩

/-- When the chunks are square-root sized, the loss relative to the
unsplit class is subexponential by chunkLoss_sublinear. -/
theorem peakArray_sqrt (w : List Tint) :
    classCount w ≤ 2^(chunkLoss w.length) * partCount (peakArray w (sqrtChunks w.length)) := by
  have h := (peakArray_spec (w := w) (sqrtChunks_sum w.length)).2.2
  rw [arrays_length] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (sqrtChunks_product w.length))

#guard peakArray [] [0] == [[]]
#guard partCount (peakArray [0,1,1,0] [2,2]) == 4

end MSSC.Covering
