import HeapBounds.SortingTrace

/-! Price a possible first visit using a conditional measure on the
formed group. No comparison to expose its orientation is charged at
formation. In particular an unvisited reservation costs nothing. -/
namespace HeapBounds.HeldSites.Calendar.Series
open HeapBounds.Inventory HeapBounds.Inventory.Lower HeapBounds.Inventory.Lower.Sorting
open HeapBounds.Inventory.Lower.Sorting.Parents HeapBounds.Inventory.Lower.Sorting.Parents.Tickets
open HeapBounds.Truncation.Concrete HeapBounds.Truncation.Concrete.Boundary
open Filter Finset
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 12000
set_option Elab.async false
local instance : Fintype State := alphabet
set_option linter.concreteInstances false

open Array63 WordPrice Matching Truncation
attribute [local instance] Routed.states Routed.starts


namespace Trace63

open scoped Classical

def reservedTable (a : Trace63) (i : thirtyOne.Pair) : Inventory.Count :=
  Routed.cost (Array63.histogram a.value) (reservation (point i))

theorem weighted (f : thirtyOne.Pair → ℝ) (z : layer5.S) :
    ∑ i, f i * reservation (point i) z = reservation f z := by
  let F (i : thirtyOne.Pair) := credit (point i)
  have e (t : Finset thirtyOne.Pair) :
      ∑ i ∈ t, f i * reservation (point i) z =
        (firstDraw z).eval (fun x => ∑ i ∈ t, f i * F i x) := by
    induction t using Finset.induction_on with
    | empty => simp [Dist.const]
    | @insert i t hi ih =>
      simp only [sum_insert hi,Dist.add,Dist.mul,ih]
      rfl
  rw [e]
  apply congrArg (firstDraw z).eval
  funext x
  cases x <;> simp [F,credit,point]

theorem reserved_cost (a : Trace63) (f : thirtyOne.Pair → ℝ) :
    Routed.cost a.reservedTable f =
      Routed.cost (Array63.histogram a.value) (reservation f) := by
  funext k s
  simp only [reservedTable,Routed.cost,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,weighted]

theorem reserved_bill (a : Trace63) (K : ℕ) :
    Routed.bill a.reservedTable Routed.change K =
      Inventory.avg (Routed.cost (Array63.histogram a.value)
        (reservation (fun i => Routed.change i K)) K) := by
  rw [Routed.bill_cost,reserved_cost]

variable [LinearOrder State] {a : Trace63}

def Output (a : Trace63) := ∀ f, Swap.Related Swap.r63.state f f →
  physical.Local63 (visitPrice f) (Array63.observed a.value f)

variable (law : a.Output)
include law

theorem value_cost {f : layer5.S → ℝ} (h : Swap.Related Swap.r63.state f f) :
    Routed.Good (Array63.histogram a.value) Boundary.law63 (1/64) f := by
  have y := from_local a.value regular Matching.record f (stable_visit h) (law f h)
  rw [Routed.Good,show Boundary.law63.eval f = Join.inputs.eval (visitPrice f) from rfl]
  exact y

theorem reservation_cost {f : thirtyOne.Pair → ℝ} (h : Swap.Related samePair f f) :
    Routed.Good a.reservedTable first5 scale5 f := by
  rw [Routed.Good,reserved_cost,← WordPrice.scale f]
  exact value_cost law (reserved h)

def start {b c : ℕ → ℝ}
    (base : ∀ᶠ k in atTop, b k = fixed (k-1) + Routed.bill (Array63.histogram a.value) Routed.plain k)
    (first : ∀ᶠ k in atTop, c k = Routed.bill a.reservedTable Routed.change k) :
    Routed.StartTests b c :=
  ⟨_,_,fun w => value_cost law (WordPrice.plain w),
    fun w => reservation_cost law (WordPrice.first w),base,first⟩

theorem population_law [DecidableEq layer5.S] :
    Law a.population (Boundary.law63.map normal63) (1/2) := by
  intro i
  let f : layer5.S → ℝ := fun x => point i (normal63 x)
  have h : Swap.Related Swap.r63.state f f := fun _ _ t => congrArg (point i) (normal63_eq t)
  have z := from_local a.value regular Matching.record f (stable_visit h) (law f h)
  rw [Array63.sum] at z
  convert z.scale 32 using 1
  · funext k s
    simp only [Trace63.population,norm,units,Inventory.Stream.tally,Array63.observed,Nat.cast_sum]
    have eq (j) :
        ((if (a.value k j s).map normal63 = some i then 1 else 0 : ℕ) : ℝ) =
          ((a.value k j s).map f).getD 0 := by
      cases a.value k j s with
      | none => simp
      | some y => by_cases e : normal63 y = i <;> simp [f,point,e]
    rw [sum_congr (s₁:=univ) rfl (fun j _ => eq j)]
    simp only [← mul_sum]
    ring
  · change 1/2 * Boundary.law63.eval f = 32 * (1/64 * Boundary.law63.eval f)
    ring


end Trace63

end
end HeapBounds.HeldSites.Calendar.Series

#print axioms HeapBounds.HeldSites.Calendar.Series.Trace63.start
#print axioms HeapBounds.HeldSites.Calendar.Series.Trace63.population_law
