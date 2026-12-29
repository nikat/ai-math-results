import HeapBounds.PairingInvariant

/-! The classes for continuation and reservation test the child
just visited. Its order relative to the untouched child is retained
until the test has been performed. -/
namespace HeapBounds.Inventory.Pairing
open Lower.Sorting Truncation Truncation.Concrete Swap
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option Elab.async false

variable {n v c p : ℕ} {a : Level n v c p}

namespace OrderLaw
open Transition
variable (o : OrderLaw a)

def Invariant (q : a.S → Bool) := ∀ ⦃x y⦄, o.pattern.state x y → q x = q y

def both (f : a.S → a.S → ℝ) := ∀ ⦃x x' y y'⦄,
  o.pattern.state x x' → o.pattern.state y y' → f x y = f x' y'

theorem split_eq {q : a.S → Bool} (hq : o.Invariant q) {f : a.S → a.S → ℝ}
    (hf : o.both f) (b : Bool) (x y : a.S) :
    vacancy a o.empty (o.normal x) (o.normal y) (Transition.split a q b f) =
    vacancy a o.empty x y (Transition.split a q b f) := by
  symm
  rw [two,two]
  simp only [Transition.split,Level.dir,Level.unknown,Dist.const]
  have eq := o.run false (o.norm x)
  refine congrArg (_ + ·) (congrArg (_ * ·) (eq.eval ?_))
  intro i j hij
  dsimp only
  rw [hq hij,hf hij (o.norm y)]

variable [Fintype a.S]

theorem propagated (f : a.Next → ℝ) :
    o.both (fun x y => o.output f (a.unknown x y)) :=
  fun _ _ _ _ u v => congrArg f (o.up.stable (.r (.u u v)))

theorem isPlain : o.up.Invariant (fun x => !a.isD x) := by
  intro x y h
  cases h with
  | l d => cases d <;> rfl
  | r d => rfl

theorem at63 : base.Invariant Boundary.take5 := by
  intro x y h
  cases h with
  | l d => cases d <;> rfl
  | r d => rfl

end OrderLaw
end
end HeapBounds.Inventory.Pairing
