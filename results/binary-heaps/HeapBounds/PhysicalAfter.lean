import HeapBounds.PhysicalAudit
import HeapBounds.SortingAccounts

/-! Conditioning on the observed history through level six leaves precisely the new labelled forest. -/
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Truncation Truncation.Concrete Truncation.Concrete.Boundary Upper Upper.Realization
open Inventory.Lower.Sorting Inventory.Lower.Sorting.Parents
open scoped Classical
noncomputable section
set_option maxHeartbeats 320000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest
open HeldSites HeldSites.Calendar HeldSites.Calendar.Matching Inventory
open Inventory.Lower.Sorting.Parents.Tickets
local instance : Fintype State := alphabet
set_option linter.concreteInstances false
attribute [local instance] Routed.states Routed.starts

variable {k : ℕ} [LinearOrder State]


def outputs63 (s : Sample k) := (batch63 s).get (value s)
def after63 (k : ℕ) (z : List Out63) := (background63 k).plug (pass63.posterior z)

theorem outputs_eq (s : Sample k) : outputs63 s = List.ofFn (actual63 s) := by
  rw [outputs63,batch63,Upper.Task.batch_get,jobs63,List.map_ofFn]
  rfl

theorem length63 (s : Sample k) : (outputs63 s).length = 2^k/64 := by
  rw [outputs_eq,List.length_ofFn]

theorem marks_eq (s : Sample k) : (outputs63 s).map pass63.mark = marks63 s :=
  pass63.batch_label (background63 k) (jobs63 s) (value s)

omit [LinearOrder State] in
theorem positive63 (hk : 6 ≤ k) : 0 < 2^k-1 := by
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  norm_num at a
  omega

theorem batch_lab (hk : 6 ≤ k) (s : Sample k) :
    (batch63 s).before.keys.Perm (List.range (2^k-1)) :=
  (compatible63 s hk).perm.trans (perm (by omega) s)

theorem fibre63 (hk : 6 ≤ k) (s : Sample k) :
    (after63 k (outputs63 s)).keys.Perm (List.range (2^k-1)) ∧
    univ.filter (fun t => (row t,outputs63 t) = (row s,outputs63 s)) =
      ranks (2^k-1) (after63 k (outputs63 s)) := by
  have h : s ∈ ranks (2^k-1) (batch63 s).before := (rank_set63 s hk).symm ▸ seen_all _
  obtain ⟨u,v⟩ := (batch63 s).fibre (positive63 hk) (batch_lab hk s) h
    (show (batch63 s).get (value s) = outputs63 s from rfl)
  refine ⟨u,Eq.trans ?_ v⟩
  rw [rank_set63 s hk,← support (by omega : 5 ≤ k)]
  ext t
  simp only [mem_filter,mem_univ,true_and,Prod.mk.injEq]
  apply and_congr_right
  intro hr
  have b : batch63 t = batch63 s := by simp only [batch63,same_jobs t hr]
  simp only [outputs63,b]

theorem seen63 (hk : 6 ≤ k) {s t : Sample k}
    (h : t ∈ ranks (2^k-1) (after63 k (outputs63 s))) :
    row t = row s ∧ outputs63 t = outputs63 s := by
  rw [← (fibre63 hk s).2] at h
  exact Prod.mk.inj (mem_filter.mp h).2

theorem sum_after63 (hk : 6 ≤ k) (U V : Sample k → ℝ)
    (h : ∀ s : Sample k, (∑ t ∈ ranks (2^k-1) (after63 k (outputs63 s)), U t) =
      ∑ t ∈ ranks (2^k-1) (after63 k (outputs63 s)), V t) : (∑ t, U t) = ∑ t, V t := by
  let tag (s : Sample k) := (row s,outputs63 s)
  let q := (univ : Finset (Sample k)).image tag
  have decompose (W : Sample k → ℝ) :
      (∑ z ∈ q, ∑ σ ∈ univ.filter (fun t : Sample k => tag t = z), W σ) = ∑ σ, W σ := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    have hi : tag i ∈ q := mem_image_of_mem tag (mem_univ i)
    simp [hi]
  rw [← decompose U,← decompose V]
  apply sum_congr rfl
  intro z hz
  obtain ⟨s,_,rfl⟩ := mem_image.mp hz
  have eq : univ.filter (fun t : Sample k => tag t = tag s) =
      ranks (2^k-1) (after63 k (outputs63 s)) := (fibre63 hk s).2
  rw [eq]
  exact h s

end
end HeapBounds.HeldVisit.Physical


#print axioms HeapBounds.HeldVisit.Physical.fibre63
