import HeapBounds.PairingPlan

/-! Units are 32 keys throughout. The three unordered and ordered
pair budgets are relative to this same denominator on every layer. -/
namespace HeapBounds.Inventory.Pairing
open Lower Lower.Sorting Truncation Truncation.Concrete Filter Finset
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option Elab.async false

variable {α : Type} [Fintype α] [LinearOrder α]

open Truncation.Concrete (Dist)
namespace Plan
variable {p : Plan α} {D E F G : Concrete.Dist α} {x y z w : ℝ}

structure Inputs (p : Plan α) (D E F G : Concrete.Dist α) (x y z w : ℝ) : Prop where
  left : Law p.left D x
  right : Law p.right E y
  extra : Law p.extra F z
  keep : Law p.keep G w
  supply : y < x
  demand : 0 < y
  more : 0 ≤ z
  flow : 0 < w

variable (h : p.Inputs D E F G x y z w)
include h

theorem Inputs.cut : Forecast (norm p.used) y := by
  have q := min_raw h.left.total_eq h.right.total_eq h.supply.ne'
  rw [min_eq_right h.supply.le] at q
  exact q

theorem Inputs.first : Law p.first D y :=
  sampled (h.demand.trans h.supply) h.left h.cut (fun k s => (p.bounds k s).1)

theorem Inputs.second : Law p.second E y :=
  sampled h.demand h.right h.cut (fun k s => (p.bounds k s).1)

theorem Inputs.active {H : Concrete.Dist α} {u : ℝ}
    (mix : ∀ f, (x-y) * D.eval f + z * F.eval f = u * H.eval f) :
    Law p.active H u := by
  intro i
  have q := ((h.left i).sub (h.first i)).add (h.extra i)
  rw [← sub_mul,mix] at q
  convert q using 1
  funext k s
  simp only [Plan.active,norm,units,Nat.cast_add,Nat.cast_sub (p.left_budget i k s)]
  ring

theorem Inputs.guard (f : α → α → ℝ) :
    Forecast (charge false p.first p.second f) (y * D.eval (fun i => E.eval (f i))) :=
  h.first.product h.second h.demand (by rw [p.size_first]; exact fun k s => (p.bounds k s).1)
    false f

theorem Inputs.nextLeft {H : Concrete.Dist α} {u : ℝ} (hu : 0 < u)
    (mix : ∀ f, (x-y) * D.eval f + z * F.eval f = u * H.eval f) (f : α → α → ℝ) :
    Forecast (charge true p.active p.active f) (u * H.eval (fun i => H.eval (f i))) :=
  (h.active mix).product (h.active mix) hu (fun k s => (p.bounds k s).2.1) true f

theorem Inputs.nextKeep (f : α → α → ℝ) :
    Forecast (charge true p.keep p.keep f) (w * G.eval (fun i => G.eval (f i))) :=
  h.keep.product h.keep h.flow (fun k s => (p.bounds k s).2.2) true f

end Plan
end
end HeapBounds.Inventory.Pairing

#print axioms HeapBounds.Inventory.Pairing.Plan.Inputs.nextLeft
