import HeapBounds.PairingValue

/-! A price channel is linear in its terminal observation. This
applies to the complete signed correction, before routing. -/
namespace HeapBounds.Inventory.Pairing
open Lower.Sorting Truncation Truncation.Concrete Swap
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option Elab.async false

variable {n v c p : ℕ} {a : Level n v c p}

open Finset
structure Linear {α : Type} (T : (α → ℝ) → ℝ) : Prop where
  add : ∀ f g, T (fun i => f i + g i) = T f + T g
  mul : ∀ c f, T (fun i => c * f i) = c * T f

namespace Linear
variable {α β : Type} {T U : (α → ℝ) → ℝ}

theorem read (i : α) : Linear (fun f : α → ℝ => f i) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem zero : Linear (fun _ : α → ℝ => (0:ℝ)) :=
  ⟨fun _ _ => (zero_add _).symm,fun _ _ => (mul_zero _).symm⟩

theorem scale (a : ℝ) (h : Linear T) : Linear (fun f => a * T f) :=
  ⟨fun f g => by rw [h.add,mul_add],fun c f => by rw [h.mul,mul_left_comm]⟩

theorem plus (h : Linear T) (g : Linear U) : Linear (fun f => T f + U f) :=
  ⟨fun f k => by rw [h.add,g.add,add_add_add_comm],fun c f => by rw [h.mul,g.mul,mul_add]⟩

theorem average (d : Concrete.Dist β) {q : (α → ℝ) → β → ℝ}
    (h : ∀ i, Linear (fun f => q f i)) : Linear (fun f => d.eval (q f)) := by
  constructor
  · intro f g
    rw [show q (fun i => f i + g i) = fun i => q f i + q g i from funext fun i => (h i).add f g,
      Dist.add]
  · intro c f
    rw [show q (fun i => c * f i) = fun i => c * q f i from funext fun i => (h i).mul c f,
      Dist.mul]

theorem sum [Fintype β] {q : (α → ℝ) → β → ℝ}
    (h : ∀ i, Linear (fun f => q f i)) : Linear (fun f => ∑ i, q f i) := by
  constructor
  · intro f g
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (h i).add f g
  · intro c f
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => (h i).mul c f

theorem table [Fintype α] [DecidableEq α] (h : Linear T) (f : α → ℝ) :
    ∑ i, f i * T (point i) = T f := by
  have p (s : Finset α) :
      ∑ i ∈ s, f i * T (point i) = T (fun j => ∑ i ∈ s, f i * point i j) := by
    induction s using Finset.induction_on with
    | empty => simpa using (h.mul 0 f).symm
    | @insert i s hi ih => simp only [sum_insert hi,h.add,h.mul,ih]
  rw [p]
  simp [point]

variable {F : (α → ℝ) → Count}
def tests (F : (α → ℝ) → Count) [DecidableEq α] : α → Count := fun i => F (point i)

variable [Fintype α] [DecidableEq α] (h : ∀ k s, Linear (fun f => F f k s))
include h

theorem cost (f : α → ℝ) : Routed.cost (tests F) f = F f := by
  funext k s
  exact (h k s).table f

theorem bill (p : α → ℕ → ℝ) (k : ℕ) :
    Routed.bill (tests F) p k = avg (F (fun i => p i k) k) := by
  rw [Routed.bill_cost,cost h]

theorem words {p : α → Routing.Pay} {d : Concrete.Dist α} {r : ℝ}
    (u : ∀ w, Forecast (F (fun i => p i w)) (r * d.eval (fun i => p i w))) :
    Routed.Observed (tests F) d r p := by
  intro w
  rw [Routed.Good,cost h]
  exact u w

end Linear
end
end HeapBounds.Inventory.Pairing
