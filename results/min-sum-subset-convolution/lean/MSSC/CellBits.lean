import MSSC.JobFilter

/-!
The number of cuts per cell is a product of binomial coefficients.
Count just the active suffix letters to bound the width of every job,
regardless of the type, number of blocks or role permutation.
-/
namespace MSSC.Covering
open Mixed Cells

theorem activeWord_length (q : List Tint) :
    (activeWord q).length = q.count 0 + q.count 1 := by
  obtain ⟨h0,h1,h2⟩ := activeWord_counts q
  rw [← count_total, h0,h1,h2,Nat.add_zero]

theorem activeWord_factorial (q : List Tint) :
    classCount (activeWord q) =
    fact (q.count 0 + q.count 1) / (fact (q.count 0) * fact (q.count 1)) := by
  obtain ⟨h0,h1,h2⟩ := activeWord_counts q
  rw [classCount,activeWord_length,mult,h0,h1,h2,show fact 0 = 1 from rfl,Nat.mul_one]

theorem activeWord_binary (q : List Tint) :
    classCount (activeWord q) ≤ 2^(activeWord q).length := by
  have weight : typeWeight [0,1] (activeWord q) = 1 := by
    rw [typeWeight, (activeWord_counts q).2.2, Nat.pow_zero]
    simp
  have h := typeWeight_upper [0,1] (activeWord q)
  rw [weight,Nat.mul_one] at h
  exact h

theorem activeWord_bound (q : List Tint) : classCount (activeWord q) ≤ 2^q.length :=
  Nat.le_trans (activeWord_binary q)
    (Nat.pow_le_pow_right (by decide) (List.length_filter_le _ _))

theorem numCuts_bound (B : Shape) : numCuts B ≤ 2^B.flatten.length := by
  induction B using pairedCells.induct with
  | case1 => exact Nat.le_refl _
  | case2 p => exact Nat.one_le_pow _ _ (by decide)
  | case3 p q bs ih =>
    rw [numCuts,List.flatten_cons,List.flatten_cons,List.length_append,List.length_append]
    apply Nat.le_trans (Nat.mul_le_mul (activeWord_bound q) ih)
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)

theorem job_maxCuts_bound {n : Nat} {q : List Tint} {a : TaskPlan (orderedType q)}
    {j : Groups (Cut n)} (hq : q ∈ histograms n) (hj : j ∈ jobsFor n q a) :
    Greedy.maxCuts j ≤ 2^n := by
  have len : a.shape.flatten.length = n := by
    rw [← a.profile.length_eq,orderedType,List.length_map,histogram_size hq]
  rw [job_maxCuts hj]
  exact Nat.le_trans (numCuts_bound _) (Nat.le_of_eq (congrArg (2^·) len))

theorem jobs_maxCuts_bound {n : Nat} {p : Policy} {j : Groups (Cut n)} (hj : j ∈ jobs n p) :
    Greedy.maxCuts j ≤ 2^n := by
  obtain ⟨q,hq,mem⟩ := List.mem_flatMap.mp hj
  exact job_maxCuts_bound hq mem

theorem profileX_active : activeWord (regionWord profileX) = regionWord profileX := by
  have hz : (regionWord profileX).count 2 = 0 := by rw [regionWord_count]; rfl
  apply List.filter_eq_self.mpr
  intro i hi
  exact bne_iff_ne.mpr fun eq => List.count_eq_zero.mp hz (eq ▸ hi)

theorem profileX_factorial :
    classCount (regionWord profileX) =
    fact (profileX 0 + profileX 1) / (fact (profileX 0) * fact (profileX 1)) := by
  have h := activeWord_factorial (regionWord profileX)
  rw [profileX_active,regionWord_count,regionWord_count] at h
  exact h

theorem profileMixed_numCuts (b : Nat) :
    numCuts (profileMixed b) = classCount (regionWord profileX)^b := by
  rw [profileMixed_eq,profileBlock,numCuts_fine,profileX_active]

theorem TaskPlan.manuscript_numCuts {w : List Tint} (y : List Tint) (b : Nat)
    (cap : ∀ i : Tint, y.count i + b*(profileZ i + profileX i) ≤ w.count i) :
    numCuts (TaskPlan.manuscript y b cap).shape =
      classCount (activeWord y) * classCount (regionWord profileX)^b := by
  rw [← profileMixed_numCuts,TaskPlan.shape,numCuts]
  cases b <;> rfl

end MSSC.Covering
