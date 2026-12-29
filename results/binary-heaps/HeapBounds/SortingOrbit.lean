import HeapBounds.SortingJoin
import HeapBounds.StoredLaw

/-! Choose a single histogram representative for each class under
the allowed permutations of unexposed siblings. Directions, guards
and pending children retain their distinguished order. -/
namespace HeapBounds.Inventory.Lower.Sorting
open Filter Topology Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false

open Truncation Truncation.Concrete Swap
open Truncation.Concrete.Count.Serial

structure Representatives {α : Type} (r : Rel α) where
  pick : α → α
  good : ∀ x, r x (pick x)
  same : ∀ ⦃x y⦄, r x y → pick x = pick y

variable {n v c p : ℕ} {a : Level n v c p} {r : Pattern a}

structure Reps (r : Pattern a) where
  known : Representatives r.known
  plain : Representatives r.plain
  pending : Representatives r.pending

namespace Reps

variable (f : Reps r)

def both : Representatives r.state where
  pick := Sum.map f.known.pick f.plain.pick
  good x := by
    cases x with
    | inl i => exact .l (f.known.good i)
    | inr i => exact .r (f.plain.good i)
  same _ _ h := by
    cases h with
    | l z => exact congrArg Sum.inl (f.known.same z)
    | r z => exact congrArg Sum.inr (f.plain.same z)

def direct : Representatives r.Dir where
  pick
    | .d x y => .d (f.both.pick x) (f.both.pick y)
    | .e j x y => .e j (f.known.pick x) (f.both.pick y)
  good x := by
    cases x with
    | d x y => exact .d (f.both.good x) (f.both.good y)
    | e j x y => exact .e (f.known.good x) (f.both.good y)
  same _ _ h := by
    cases h with
    | d u w => simp only [f.both.same u,f.both.same w]
    | e u w => simp only [f.known.same u,f.both.same w]

def pendingPair : Representatives r.pair where
  pick t := (f.both.pick t.1,f.both.pick t.2)
  good _ := ⟨f.both.good _,f.both.good _⟩
  same _ _ h := Prod.ext (f.both.same h.1) (f.both.same h.2)

variable (key : a.S → ℕ) (inj : Function.Injective key)

def arrange (x y : a.S) : a.Plain :=
  if key x ≤ key y then .u x y else .u y x

include inj in
theorem unordered (x y : a.S) : arrange key x y = arrange key y x := by
  rcases lt_trichotomy (key x) (key y) with h|h|h
  · simp [arrange,h.le,h.not_ge]
  · rw [inj h]
  · simp [arrange,h.le,h.not_ge]

def plainChild (inj : Function.Injective key) : Representatives r.Plain where
  pick
    | .u x y => arrange key (f.both.pick x) (f.both.pick y)
    | .q x y => .q (f.pending.pick x) (f.both.pick y)
  good x := by
    cases x with
    | q x y => exact .q (f.pending.good x) (f.both.good y)
    | u x y =>
      dsimp only [arrange]
      split
      · exact .u (f.both.good x) (f.both.good y)
      · exact .rev (f.both.good x) (f.both.good y)
  same _ _ h := by
    cases h with
    | u l w => simp only [f.both.same l,f.both.same w]
    | q l w => simp only [f.pending.same l,f.both.same w]
    | rev l w =>
      simp only [f.both.same l,f.both.same w]
      exact unordered key inj _ _

def grow (inj : Function.Injective key) (hp : p ≤ v+1) : Reps (r.next hp) :=
  ⟨f.direct,f.plainChild key inj,f.pendingPair⟩

end Reps

def reps3 : Reps r3 := ⟨⟨id,fun _ => rfl,fun _ _ h => h⟩,
  ⟨id,fun _ => rfl,fun _ _ h => h⟩,⟨id,fun _ => rfl,fun _ _ h => h⟩⟩
def reps7 : Reps r7 := reps3.grow Hist.r3 Hist.i3 (by decide)
def reps15 : Reps r15 := reps7.grow Hist.r7 Hist.i7 (by decide)
def reps31 : Reps r31 := reps15.grow Hist.r15 Hist.i15 (by decide)

def normal : State → State := reps31.both.pick
theorem normal_eq {x y : State} (h : r31.state x y) : normal x = normal y := reps31.both.same h
theorem normalized (x : State) : r31.state x (normal x) := reps31.both.good x

theorem idempotent (x : State) : normal (normal x) = normal x := (normal_eq (normalized x)).symm

end
end HeapBounds.Inventory.Lower.Sorting

#print axioms HeapBounds.Inventory.Lower.Sorting.normal_eq
#print axioms HeapBounds.Inventory.Lower.Sorting.normalized
