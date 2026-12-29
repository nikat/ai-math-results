import HeapBounds.PartnerReceipt
import HeapBounds.SortingBirth
import HeapBounds.SortingOrbit

/-!
# Histogram of the actual outputs

Each selected output contributes once to the histogram of normalized
31-key states. The injection into physical top rows gives its size bound.
-/
namespace HeapBounds.HeldSites.Calendar
open HeapBounds.Shuffle HeapBounds.Seven HeapBounds.EarlyProgram HeapBounds.MarkedBuild
open HeapBounds.Inventory HeapBounds.Inventory.Lower.Fifteen
open HeapBounds.Inventory.Lower.Fifteen.Allocation HeapBounds.HeldVisit
open HeapBounds.HeldVisit.Posterior.Exact.Twin31 (Input)
open HeapBounds.HeldVisit.Posterior.Exact.Transfer31 (Balanced order)
open scoped Classical
noncomputable section

open Finset Filter
open HeapBounds.Inventory.Lower (Raw norm units)
open HeapBounds.Truncation.Concrete HeapBounds.Truncation.Concrete.Swap
open HeapBounds.Inventory.Lower.Sorting
open HeapBounds.Inventory.Lower.Sorting.Runs

local instance : Fintype State := alphabet
set_option linter.concreteInstances false

namespace Series

variable (p : Series)

def used (k : ℕ) (s : Sample k) := univ.filter fun i => (p.atSlot k i s).isSome

def rowIndex (k : ℕ) (s : Sample k) (i : Fin (2^k)) :=
  match p.atSlot k i s with
  | none => 0
  | some (q,_) => q.y

theorem used_bound (k : ℕ) (s : Sample k) : (p.used k s).card ≤ 2^k / 32 := by
  rw [← card_range (2^k / 32)]
  refine card_le_card_of_injOn (p.rowIndex k s) ?_ ?_
  · intro i hi
    cases h : p.atSlot k i s with
    | none => simp [used,h] at hi
    | some r => simpa [rowIndex,h] using r.1.last
  · intro i hi j hj eq
    by_contra ne
    cases a : p.atSlot k i s with
    | none => simp [used,a] at hi
    | some u =>
      cases b : p.atSlot k j s with
      | none => simp [used,b] at hj
      | some v =>
        exact (p.separate k i j ne s u.1 v.1 u.2 v.2 a b).top
          (by simpa [rowIndex,a,b] using eq)

def population : Batch State := fun x k s =>
  ∑ i, if (realizedAt (p.atSlot k i) s).map normal = some x then 1 else 0

theorem population_eq (k : ℕ) (s : Sample k) :
    total p.population k s = (p.used k s).card := by
  simp only [total,population]
  rw [sum_comm,used,show ∀ t : Finset (Fin (2^k)), t.card = ∑ _ ∈ t, (1:ℕ) from fun t => by simp, sum_filter]
  refine sum_congr rfl ?_
  intro i _
  cases z : p.atSlot k i s <;> simp [realizedAt,z]

def parents : Parents where
  population := p.population
  bound k s := (p.population_eq k s).le.trans (p.used_bound k s)

def charges : Raw := fun k s => ∑ i, spent (p.atSlot k i) s

theorem fee_eq (k : ℕ) (s : Sample k) :
    norm p.charges k s = Stream.tally (p.stream Meter.fee).paid k s := by
  simp only [norm,units,charges,Stream.tally,stream,realized,Nat.cast_sum,mul_sum]
  exact congrArg (· / (2:ℝ)^k) (sum_congr rfl fun i _ =>
    congrArg (fun x : ℝ => 32*x) ((p.valid k i).fee s).2.symm)

def test (x : State) := fun y => point x (normal y)

theorem consistent (x : State) : Related r31.state (test x) (test x) := by
  intro u v h
  exact congrArg (point x) (normal_eq h)

theorem test_unit (x y : State) : test x y ∈ Set.Icc 0 1 := by
  unfold test point
  split <;> simp

def mark (x : State) : Meter := Meter.mark (test x) (consistent x) (test_unit x)

theorem mark_eq (x : State) (k : ℕ) (s : Sample k) :
    norm (p.parents.population x) k s = Stream.tally (p.stream (mark x)).paid k s := by
  simp only [parents,population,norm,units,Stream.tally,stream,realized,Nat.cast_sum,mul_sum]
  congr 1
  refine sum_congr rfl ?_
  intro i _
  rw [mark,((p.valid k i).mark (test x) (consistent x) (test_unit x) s).2]
  cases h : realizedAt (p.atSlot k i) s <;> simp [test,point]

end Series

end
end HeapBounds.HeldSites.Calendar
#print axioms HeapBounds.HeldSites.Calendar.Series.parents
#print axioms HeapBounds.HeldSites.Calendar.Series.fee_eq
#print axioms HeapBounds.HeldSites.Calendar.Series.mark_eq
