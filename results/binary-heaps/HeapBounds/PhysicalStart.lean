import HeapBounds.PhysicalLaunch
import HeapBounds.PhysicalHistory

/-! Initial histories for subsequent passes, recording the physical outputs and the parent identities. -/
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


theorem history63 (hk : 6 ≤ k) :
    Upper.History (fun s : Sample k => (row s,outputs63 s)) (fun z => after63 k z.2) :=
  fibre63 hk

omit [LinearOrder State] in
theorem history31 (hk : 5 ≤ k) :
    Upper.History (row (k:=k))
      (fun rows => pack (residual k ++ List.ofFn (fun i => l.full (rows i)))) :=
  by
  intro s
  refine ⟨perm hk s,?_⟩
  ext t
  change _ ↔ t ∈ ranks (2^k-1) (frontier s)
  rw [← support hk s]
  simp only [mem_filter,mem_univ,true_and]

theorem projected63 (hk : 6 ≤ k) (g : List Job63 → List layer5.S → ℝ) :
    Inventory.avg (fun s : Sample k => g (jobs63 s) (marks63 s)) =
      Inventory.avg (fun s : Sample k => (pass63.product (jobs63 s)).eval (g (jobs63 s))) :=
  (history31 (by omega : 5 ≤ k)).projected_on pass63 (background63 k) jobs63 (positive63 hk)
    (fun s _ h => same_jobs s h) (fun s => compatible63 s hk) g

end
end HeapBounds.HeldVisit.Physical


#print axioms HeapBounds.HeldVisit.Physical.history63
