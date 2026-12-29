import HeapBounds.SortingActual

/-! Recover the number of active slots and their canonical labels,
with no contribution from the padding of the calendar. -/
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Truncation.Concrete Truncation.Concrete.Boundary Upper Upper.Realization
open Inventory.Lower.Sorting Inventory.Lower.Sorting.Parents
open scoped Classical
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest

open HeldSites HeldSites.Calendar HeldSites.Calendar.Matching Inventory
open Inventory.Lower.Sorting.Parents.Tickets
local instance : Fintype State := alphabet
set_option linter.concreteInstances false

variable {k : ℕ}


open Series (Trace63 Array63)
open Truncation
attribute [local instance] Routed.states Routed.starts
variable [LinearOrder State]


def pad63 (i : Index63 k) : Fin (2^k) := ⟨i.val,by have := i.isLt; omega⟩

omit [LinearOrder State] in
theorem unpad63 {M : Type} [AddCommMonoid M] (f : Fin (2^k) → M)
    (h : ∀ i, 2^k/64 ≤ i.val → f i = 0) :
    (∑ i, f i) = ∑ j : Index63 k, f (pad63 j) := by
  let t := univ.filter (fun i : Fin (2^k) => i.val < 2^k/64)
  have a : ∑ i ∈ t, f i = ∑ i, f i := by
    apply sum_subset (subset_univ _)
    intro i _ z
    exact h i (le_of_not_gt fun e => z (mem_filter.mpr ⟨mem_univ _,e⟩))
  rw [← a]
  symm
  refine sum_bij (fun j _ => pad63 j) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun j _ => mem_filter.mpr ⟨mem_univ _,j.isLt⟩
  · exact fun _ _ _ _ e => Fin.ext (congrArg (@Fin.val (2^k)) e)
  · exact fun i hi => ⟨⟨i.val,(mem_filter.mp hi).2⟩,mem_univ _,rfl⟩

def actual63 (s : Sample k) (i : Index63 k) := pass63.outcome (value s) (job63 s i)
def raw63 (s : Sample k) (i : Index63 k) := pass63.mark (actual63 s i)
def canon63 (s : Sample k) (i : Index63 k) := normal63 (raw63 s i)

theorem active63 (s : Sample k) (i : Index63 k) :
    session63.value k (pad63 i) s = some (raw63 s i) := by
  change (marks63 s)[i.val]? = _
  rw [List.getElem?_eq_getElem (by rw [number63]; exact i.isLt)]
  simp [marks63,Upper.Task.marks,jobs63,raw63,actual63]

theorem inert63 (s : Sample k) {i : Fin (2^k)} (h : 2^k/64 ≤ i.val) :
    session63.value k i s = none := by
  have a := mt (read63_active s i).mp (not_lt.mpr h)
  cases e : session63.value k i s <;> simp [e] at a ⊢

theorem census63 [DecidableEq layer5.S] (s : Sample k) (x : layer5.S) :
    session63.population x k s = Fintype.card {i // canon63 s i = x} := by
  unfold Trace63.population
  rw [unpad63 (k:=k) _ (by intro i hi; simp [inert63 s hi])]
  erw [Fintype.card_subtype]
  simp [active63,canon63]
  congr 1

theorem total63 [DecidableEq layer5.S] (s : Sample k) :
    Lower.Sorting.total session63.population k s = 2^k/64 := by
  unfold Lower.Sorting.total
  simp only [census63]
  rw [← Fintype.card_sigma,Fintype.card_congr (Equiv.sigmaFiberEquiv (canon63 s))]
  exact Fintype.card_fin _

theorem limit63 [DecidableEq layer5.S] (k : ℕ) (s : Sample k) :
    Lower.Sorting.total session63.population k s ≤ 2^k/32 := by
  rw [total63]
  exact Nat.div_le_div_left (by decide) (by decide)


end
end HeapBounds.HeldVisit.Physical

#print axioms HeapBounds.HeldVisit.Physical.census63
#print axioms HeapBounds.HeldVisit.Physical.total63
