import HeapBounds.SortingOrbit
import HeapBounds.SortingSteps

/-! Projection of one join through the equivalence on child storage.
All four events used in the inventory forecast respect this relation. -/
namespace HeapBounds.Inventory.Lower.Sorting
open Filter Topology Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false

open Truncation Truncation.Concrete Boundary
open Swap (Agree Related Either r3 r7 r31 r63)
open HeldVisit.Storage (left_test right_test refl31)

namespace Parents

theorem known_eq {x y : State} (h : r31.state x y) :
    r31.known (asKnown thirtyOne default31 x) (asKnown thirtyOne default31 y) := by
  cases h with
  | l a => exact a
  | r _ =>
    have t := refl31 (.inl default31)
    cases t with
    | l a => exact a

theorem matched_agree {x x' y y' : thirtyOne.Known}
    (a : r31.known x x') (b : r31.known y y') :
    Agree r63.state (Join.matched (x,y)) (Join.matched (x',y')) := by
  have l := Swap.law63.vacant true (x:=.e false x (.inl y)) (y:=.e false x' (.inl y'))
    (.e a (.l b))
  have r := Swap.law63.vacant true (x:=.e true y (.inl x)) (y:=.e true y' (.inl x'))
    (.e b (.l a))
  have t := Swap.law63.vacant true (x:=.d (.inl y) (.inl x)) (y:=.d (.inl y') (.inl x'))
    (.d (.l b) (.l a))
  have z : Agree r63.state (thirtyOne.form (Dist.point (x,y)) true)
      (thirtyOne.form (Dist.point (x',y')) true) :=
    (l.mix r (Prob.ratio 30 61 (by decide))).lift
  exact (z.tests 1).mix t.lift Prob.half

theorem ordinary_agree {x x' y y' : State}
    (a : r31.state x x') (b : r31.state y y') :
    Agree r63.state (Join.applyJoin (.inr (x,y))) (Join.applyJoin (.inr (x',y'))) :=
  (Swap.law63.vacant true (x:=.d x y) (y:=.d x' y') (.d a b)).lift (p:=by decide)

def Stable (f : Join.Input → ℝ) :=
  (∀ x y, f (asPair (normal x) (normal y)) = f (asPair x y)) ∧
  (∀ x y, f (.inr (normal x,normal y)) = f (.inr (x,y)))

theorem stable_fee : Stable joinCharge := by
  constructor <;> intro x y
  · exact congrArg ((1:ℝ) + ·) (matched_agree (known_eq (normalized x)) (known_eq (normalized y))).fee.symm
  · exact congrArg ((1:ℝ) + ·) (ordinary_agree (normalized x) (normalized y)).fee.symm

theorem stable_visit {f : layer5.S → ℝ} (q : Related r63.state f f) :
    Stable (fun i => (Join.applyJoin i).out.eval f) := by
  constructor <;> intro x y
  · exact ((matched_agree (known_eq (normalized x)) (known_eq (normalized y))).eval q).symm
  · exact ((ordinary_agree (normalized x) (normalized y)).eval q).symm

theorem stable_event {a : layer5.S → Bool} (q : ∀ ⦃x y⦄, r63.state x y → a x = a y) :
    Stable (event a) :=
  stable_visit (f:=Dist.indicator a) (fun _ _ r => by simp [Dist.indicator,q r])

theorem score_seven {x y} (h : r7.state x y) : score7 x = score7 y := by
  cases h with
  | l _ => rfl
  | r q =>
    change r3.Plain _ _ at q
    cases q with
    | u l r => rw [Swap.Pattern.exactState.mp l,Swap.Pattern.exactState.mp r]
    | rev l r =>
      rw [Swap.Pattern.exactState.mp l,Swap.Pattern.exactState.mp r]
      exact add_comm _ _
    | q _ r => rw [Swap.Pattern.exactState.mp r]; rfl

theorem score_fifteen {x y} (h : Swap.r15.state x y) : score15 x = score15 y := by
  cases h with
  | l _ => rfl
  | r q =>
    change r7.Plain _ _ at q
    cases q with
    | u l r => exact congrArg₂ Nat.add (score_seven l) (score_seven r)
    | rev l r => exact (congrArg₂ Nat.add (score_seven l) (score_seven r)).trans (add_comm _ _)
    | q _ _ => rfl

theorem score_thirty {x y} (h : r31.state x y) : score31 x = score31 y := by
  cases h with
  | l _ => rfl
  | r q =>
    change Swap.r15.Plain _ _ at q
    cases q with
    | u l r => exact congrArg₂ Nat.add (score_fifteen l) (score_fifteen r)
    | rev l r => exact (congrArg₂ Nat.add (score_fifteen l) (score_fifteen r)).trans (add_comm _ _)
    | q _ _ => rfl

theorem score_sixty {x y} (h : r63.state x y) : score63 x = score63 y := by
  cases h with
  | l _ => rfl
  | r q =>
    change r31.Plain _ _ at q
    cases q with
    | u l r => exact congrArg₂ Nat.add (score_thirty l) (score_thirty r)
    | rev l r => exact (congrArg₂ Nat.add (score_thirty l) (score_thirty r)).trans (add_comm _ _)
    | q _ _ => rfl

theorem free_eq {x y} (h : r63.state x y) : unreserved x = unreserved y := by
  cases h with
  | l _ => rfl
  | r q =>
    change r31.Plain _ _ at q
    cases q with
    | u l r => exact congrArg Bool.not (congrArg₂ (· || ·) (right_test l) (right_test r))
    | rev l r =>
      exact congrArg Bool.not ((congrArg₂ (· || ·) (right_test l) (right_test r)).trans (Bool.or_comm _ _))
    | q _ _ => rfl

theorem stableT : Stable (event unreserved) := stable_event (fun _ _ h => free_eq h)
theorem stableX : Stable (event scoreX) :=
  stable_event (fun _ _ h => by unfold scoreX; rw [free_eq h,score_sixty h])
theorem stableZ : Stable (event scoreZ) :=
  stable_event (fun _ _ h => by unfold scoreZ; rw [free_eq h,score_sixty h])

theorem prefix_eq {x y} (h : r63.state x y) : highPrefix x = highPrefix y := by
  cases h with
  | r _ => rfl
  | l a =>
    change r31.Dir _ _ at a
    cases a with
    | e _ _ => rfl
    | d q _ =>
      cases q with
      | r _ => rfl
      | l b =>
        change Swap.r15.Dir _ _ at b
        cases b with
        | e _ _ => rfl
        | d q _ =>
          cases q with
          | r _ => rfl
          | l c =>
            change r7.Dir _ _ at c
            cases c with
            | e _ _ => rfl
            | d q _ =>
              cases q with
              | r _ => rfl
              | l z =>
                change r3.Dir _ _ at z
                cases z <;> rfl

theorem stableY : Stable (event highPrefix) := stable_event (fun _ _ h => prefix_eq h)

end Parents

end
end HeapBounds.Inventory.Lower.Sorting
