import HeapBounds.PartnerPopulation

/-!
# Building the sorting record from the matching counts

Only a deterministic accounting equality for the canonical contracts remains
as input. All concentration and population fields use the actual sites.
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

open HeapBounds.Truncation.Concrete.Boundary

variable (p : Series)

def canonical (f : Contract → ℝ) : Inventory.Count :=
  Stream.tally (fun k i s => 32 * costAt (p.atSlot k i) f s)

structure Census where
  extra : ∀ k, Sample k → ℕ → Contract
  counted : ∀ᶠ k in atTop, ∀ s (f : Contract → ℝ), p.canonical f k s =
    expected (fun t => f (Paid.next t)) (fun j => f (Paid.pair j j)) k s +
      (∑ j ∈ range (crossing k s), 32 * f (extra k s j))/(2:ℝ)^k

variable (u : p.Census)

def Census.layer (u : p.Census) (f : Contract → ℝ) (B : ℝ) (b : 0 ≤ B)
    (small : ∀ q, |f q| ≤ B) (m : Meter) (Y : Inventory.Count)
    (observed : ∀ k s, Y k s = Stream.tally (p.stream m).paid k s)
    (eq : ∀ k i s, sample (p.atSlot k i) m.price s = costAt (p.atSlot k i) f s) :
    Layer Y (fun t => f (Paid.next t)) (fun j => f (Paid.pair j j)) where
  draws := p.stream m
  extra k s j := f (u.extra k s j)
  bound := B
  nonneg := b
  small _ _ _ _ := small _
  observed := Eventually.of_forall observed
  counted := by
    filter_upwards [u.counted] with k h
    intro s
    simpa only [canonical,Stream.tally,stream,predicted,eq] using h s f

def fees (u : p.Census) :
    Layer (norm p.charges) (fun t => (Paid.next t).fee) (fun j => (Paid.pair j j).fee) :=
  u.layer p Step.fee (17:ℕ) (by positivity)
    (fun q => by rw [abs_of_nonneg q.cap.1]; exact q.cap.2)
    Meter.fee _ p.fee_eq (fun k i s => ((p.valid k i).fee s).1)

theorem output_eq (t : Token) : (Paid.next t).out = Boundary.output t := by
  cases t with
  | held c => exact Paid.charged_out c
  | mixed | same => rfl

def marks (u : p.Census) (x : State) :
    Layer (norm (p.parents.population x))
      (fun t => (Boundary.output t).eval (test x))
      (fun j => (normalPair j j).eval (test x)) := by
  have e : Boundary.output = (fun t => (Paid.next t).out) :=
    funext fun t => (output_eq t).symm
  rw [e]
  exact u.layer p (fun q => q.out.eval (test x)) 1 (by norm_num)
    (fun q => by
      have h := q.out.bounds (test_unit x)
      rw [abs_of_nonneg h.1]
      exact h.2)
    (mark x) _ (p.mark_eq x) (fun k i s =>
      ((p.valid k i).mark (test x) (consistent x) (test_unit x) s).1)

def record [LinearOrder State] (u : p.Census) :
    Runs.Record p.parents normal (norm p.charges) where
  mark := by
    intro i
    convert p.marks u i using 1 <;> funext w <;> congr 1 <;> funext x <;>
      by_cases h : normal x = i <;> simp [test,point,h]
  fee := p.fees u

end Series

end
end HeapBounds.HeldSites.Calendar
#print axioms HeapBounds.HeldSites.Calendar.Series.record
