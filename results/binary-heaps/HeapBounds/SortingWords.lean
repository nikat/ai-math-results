import HeapBounds.SortingCalendar
import HeapBounds.RoutedLower

/-! The boundary resolves pending calls before continuing. Its
actual machine therefore preserves the swap relation for every
finite word of high and low requests. -/
namespace HeapBounds.Inventory.Lower.Sorting
open Filter Topology Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false

open Truncation Truncation.Concrete Boundary
local instance : Fintype State := alphabet
set_option linter.concreteInstances false

namespace Parents

namespace WordPrice
open Swap (Related Agree r63 r31)
open Routed

def ordinaryPrice (w : Routing.Word) (z : layer5.S) := (ordinary (Dist.point z)).total w

def switchPrice (w : Routing.Word) (z : thirtyOne.Pair) := (Routed.start (Dist.point z)).diff w

theorem settled {x y} (h : r63.returned x y) :
    Agree r63.state (unsealed.resolve x) (unsealed.resolve y) := by
  cases h with
  | l a => exact (Agree.same a).lift (p:=by decide)
  | r a => exact Swap.law63.clear true a

theorem run (b : Bool) {x y} (h : r63.state x y) :
    Agree r63.state (run5.run b x) (run5.run b y) := by
  cases b
  · cases h with
    | l a =>
      have z : Agree r63.state (unsealed.knownL true _) (unsealed.knownL true _) :=
        (Swap.law63.knownH true a).mix (Swap.law63.K true a).lift _
      exact z.lift (p:=by decide)
    | r a => exact ((Swap.law63.L true a).bind (fun _ _ z => settled z)).lift (p:=by decide)
  · cases h with
    | l a => exact (Swap.law63.knownH true a).lift (p:=by decide)
    | r a => exact (Swap.law63.H true a).lift (p:=by decide)

theorem quote (w : Guard.Word) : Related r63.state (fun z => run5.quote z w)
    (fun z => run5.quote z w) := by
  induction w with
  | nil =>
    intro x y h
    simp only [Machine.quote,List.map_nil,Machine.charge,Machine.close,zero_add]
    exact Swap.law63.finish h
  | cons b w ih =>
    intro x y h
    exact (run5.price x b w).trans ((run (letter b) h ih).trans (run5.price y b w).symm)

theorem plain (w : Routing.Word) : Related r63.state (ordinaryPrice w) (ordinaryPrice w) := by
  intro x y h
  erw [ordinaryPrice,ordinaryPrice,Concrete.ordinary,Concrete.ordinary,Machine.fromLaw_total,Machine.fromLaw_total]
  exact quote (letters w) h

def samePair (x y : thirtyOne.Pair) := r31.known x.1 y.1 ∧ r31.known x.2 y.2

theorem first (w : Routing.Word) : Related samePair (switchPrice w) (switchPrice w) := by
  intro x y h
  have q := quote (letters w)
  have d := q (x:=.inl (.d (.inl x.1) (.inl x.2))) (y:=.inl (.d (.inl y.1) (.inl y.2)))
    (.l (.d (.l h.1) (.l h.2)))
  have e := q (x:=.inl (.e false x.1 (.inl x.2))) (y:=.inl (.e false y.1 (.inl y.2)))
    (.l (.e h.1 (.l h.2)))
  have f := q (x:=.inl (.e true x.2 (.inl x.1))) (y:=.inl (.e true y.2 (.inl y.1)))
    (.l (.e h.2 (.l h.1)))
  simp only [switchPrice,Routed.start,Switch.diff,Machine.first]
  erw [Machine.fromLaw_total,Machine.fromLaw_total,Machine.fromLaw_total,Machine.fromLaw_total]
  exact congrArg₂ (· - ·)
    (congrArg (_ + ·) (congrArg₂ (Prob.ratio 30 61 (by decide)).combine e f)) d

end WordPrice
end Parents

end
end HeapBounds.Inventory.Lower.Sorting
