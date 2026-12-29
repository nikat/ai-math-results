import HeapBounds.SortingWords
import HeapBounds.AdaptiveHigh

/-! The joint reservation price after orientation is invariant even
when the plain children are exchanged at multiple levels. -/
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
open Swap (Related r63 r31 r15)
open Truncation.Concrete.Count.Adaptive (acceptance total_eq draw)

def credit (g : thirtyOne.Pair → ℝ) : Option thirtyOne.Pair → ℝ
  | none => 0
  | some t => g t

def reservation (g : thirtyOne.Pair → ℝ) (z : layer5.S) :=
  (firstDraw z).eval (credit g)

theorem fair_swap (x y : ℝ) : Prob.half.combine x y = Prob.half.combine y x := by
  simp only [Prob.combine,Prob.half,Prob.reciprocal]
  push_cast
  ring

variable {g : thirtyOne.Pair → ℝ} (hg : Related samePair g g)

def attach (g : thirtyOne.Pair → ℝ) (t : State) (x : Option thirtyOne.Known) :=
  credit g (x.map fun i => (i,asKnown thirtyOne default31 t))

def admit (x y : fifteen.S) : Option thirtyOne.Known :=
  if score15 x ≤ 7 then some (.d x y) else none

include hg

theorem admit_eq {x y x' y' : fifteen.S} {t u : State}
    (a : r15.state x x') (b : r15.state y y') (c : r31.state t u) :
    attach g t (admit x y) = attach g u (admit x' y') := by
  unfold admit
  rw [score_fifteen a]
  split
  · exact hg (x:=(.d x y,asKnown thirtyOne default31 t))
      (y:=(.d x' y',asKnown thirtyOne default31 u)) ⟨.d a b,known_eq c⟩
  · rfl

theorem ordered_winner {x y t u : State} (a : r31.state x y) (b : r31.state t u) :
    (onWinner x).eval (attach g t) = (onWinner y).eval (attach g u) := by
  cases a with
  | l z =>
    change r15.Dir _ _ at z
    cases z with
    | d l r => exact admit_eq hg l r b
    | e _ _ => rfl
  | r z =>
    change r15.Plain _ _ at z
    cases z with
    | u l r => exact congrArg₂ Prob.half.combine (admit_eq hg l r b) (admit_eq hg r l b)
    | rev l r =>
      exact (congrArg₂ Prob.half.combine (admit_eq hg l r b) (admit_eq hg r l b)).trans
        (fair_swap _ _)
    | q _ _ => rfl

theorem ordered {x y t u : State} (a : r31.state x y) (b : r31.state t u) :
    (onOrdered x t).eval (credit g) = (onOrdered y u).eval (credit g) := by
  unfold onOrdered
  rw [HeldVisit.Storage.right_test b]
  split
  · exact ordered_winner hg a b
  · rfl

theorem reserved : Related r63.state (reservation g) (reservation g) := by
  intro x y h
  cases h with
  | l _ => rfl
  | r z =>
    change r31.Plain _ _ at z
    cases z with
    | u l r => exact congrArg₂ Prob.half.combine (ordered hg l r) (ordered hg r l)
    | rev l r =>
      exact (congrArg₂ Prob.half.combine (ordered hg l r) (ordered hg r l)).trans
        (fair_swap _ _)
    | q _ _ => rfl

omit hg in
theorem scale (g : thirtyOne.Pair → ℝ) :
    (1/64) * law63.eval (reservation g) = scale5 * first5.eval g := by
  have q : draw.probability Option.isSome = 64 * scale5 := by
    rw [acceptance,total_eq]
    norm_num [scale5]
  have hp : 0 < draw.probability Option.isSome := by rw [q]; norm_num [scale5]
  have e := Dist.given_eval draw Option.isSome hp (fun x => g (x.getD (default31,default31)))
  have f (x : Option thirtyOne.Pair) :
      Dist.indicator Option.isSome x * g (x.getD (default31,default31)) = credit g x := by
    cases x <;> simp [credit,Dist.indicator]
  rw [funext f,q] at e
  change first5.eval g * _ = law63.eval (reservation g) at e
  rw [← e]
  ring

end WordPrice
end Parents

end
end HeapBounds.Inventory.Lower.Sorting

#print axioms HeapBounds.Inventory.Lower.Sorting.Parents.WordPrice.reserved
#print axioms HeapBounds.Inventory.Lower.Sorting.Parents.WordPrice.scale
