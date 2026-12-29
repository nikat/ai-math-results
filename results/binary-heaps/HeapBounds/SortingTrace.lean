import HeapBounds.SortingReadings
import HeapBounds.SortingNormal
import HeapBounds.PartnerBuild
import HeapBounds.RoutedFixed

/-! Apply the physical 31-key construction to the next observations.
The two fixed-word conclusions refer to the actual histograms. -/
namespace HeapBounds.HeldSites.Calendar.Series
open HeapBounds.Inventory HeapBounds.Inventory.Lower HeapBounds.Inventory.Lower.Sorting
open HeapBounds.Inventory.Lower.Sorting.Parents HeapBounds.Inventory.Lower.Sorting.Parents.Tickets
open HeapBounds.Truncation.Concrete HeapBounds.Truncation.Concrete.Boundary
open Filter Finset
noncomputable section
set_option maxHeartbeats 100000
set_option maxRecDepth 12000
set_option Elab.async false
local instance : Fintype State := alphabet
set_option linter.concreteInstances false

open Array63 WordPrice Matching Truncation
attribute [local instance] Routed.states Routed.starts

def visitPrice (f : layer5.S → ℝ) (i : Join.Input) := (Join.applyJoin i).out.eval f

structure Trace63 where
  value : Array63 layer5.S
  choice : Array63 thirtyOne.Pair
  tests : ∀ k, Fin (2^k) → Sample k → Fin 14

namespace Trace63
variable (a : Trace63)

def paid : Reading63 := fun k i s => 64 * (a.tests k i s).val

theorem bounded : Small63 a.paid := by
  refine ⟨64 * 13,fun k i s => ?_⟩
  unfold paid
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_lt_succ (a.tests k i s).isLt)
    (by norm_num)

variable [LinearOrder State]

structure Local : Prop where
  values : ∀ f, Swap.Related Swap.r63.state f f →
    physical.Local63 (visitPrice f) (Array63.observed a.value f)
  choices : ∀ g, Swap.Related samePair g g →
    physical.Local63 (visitPrice (reservation g)) (Array63.observed a.choice g)
  formation : physical.Local63 joinCharge a.paid

variable {a} (law : a.Local)
include law

theorem prices {f : layer5.S → ℝ} (h : Swap.Related Swap.r63.state f f) :
    Routed.Good (Array63.histogram a.value) law63 (1/64) f :=
  by
    have y := from_local a.value regular Matching.record f (stable_visit h) (law.values f h)
    rw [Routed.Good]
    rw [show law63.eval f = Join.inputs.eval (visitPrice f) from rfl]
    exact y

theorem changes {g : thirtyOne.Pair → ℝ} (h : Swap.Related samePair g g) :
    Routed.Good (Array63.histogram a.choice) first5 scale5 g := by
  rw [Routed.Good,← WordPrice.scale g]
  have y := from_local a.choice regular Matching.record g (stable_visit (reserved h)) (law.choices g h)
  rw [show law63.eval (reservation g) = Join.inputs.eval (visitPrice (reservation g)) from rfl]
  exact y

theorem plain_words :
    Routed.Observed (Array63.histogram a.value) law63 (1/64) Routed.ordinaryWord :=
  fun w => prices law (WordPrice.plain w)

theorem first_words : Routed.Observed (Array63.histogram a.choice) first5 scale5 Routed.firstWord :=
  fun w => changes law (WordPrice.first w)

def initial {b c : ℕ → ℝ}
    (base : ∀ᶠ k in atTop, b k = fixed (k-1) + Routed.bill (Array63.histogram a.value) Routed.plain k)
    (first : ∀ᶠ k in atTop, c k = Routed.bill (Array63.histogram a.choice) Routed.change k) :
    Routed.StartTests b c :=
  ⟨_,_,plain_words law,first_words law,base,first⟩

omit law in
def population [DecidableEq layer5.S] (a : Trace63) : Batch layer5.S :=
  fun i k s => ∑ j, if (a.value k j s).map normal63 = some i then 1 else 0

theorem law63 [DecidableEq layer5.S] :
    Law a.population (Boundary.law63.map normal63) (1/2) := by
  intro i
  let f : layer5.S → ℝ := fun x => point i (normal63 x)
  have h : Swap.Related Swap.r63.state f f := fun _ _ t => congrArg (point i) (normal63_eq t)
  have z := from_local a.value regular Matching.record f (stable_visit h) (law.values f h)
  rw [Array63.sum] at z
  convert z.scale 32 using 1
  · funext k s
    simp only [population,norm,units,Inventory.Stream.tally,Array63.observed,Nat.cast_sum]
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

#print axioms HeapBounds.HeldSites.Calendar.Series.Trace63.initial
#print axioms HeapBounds.HeldSites.Calendar.Series.Trace63.law63
