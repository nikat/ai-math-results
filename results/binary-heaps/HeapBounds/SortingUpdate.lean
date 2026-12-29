import HeapBounds.SortingPadding

/-! Transfer a role count to its exact conditional mean.
No rounding is needed because spare slots are still present. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation.Concrete Inventory Inventory.Lower
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 15000
set_option Elab.async false

namespace Task


open Filter Inventory.Pairing
variable {ι β : ℕ → Type} {α : Type} (a : ∀ k, Task (ι k) α (β k))
    (jobs : ∀ k, Sample k → List (ι k)) (ys : ∀ k, Sample k → List α)

variable {γ : Type} [LinearOrder γ]
    (tag : α → Tag γ) (r : Role) (i : γ)
    (labels : ∀ k, Sample k → List (Tag γ))

def prediction (f : α → ℝ) : Count := fun k s =>
  32 * ((jobs k s).map (fun j => ((a k).law j).eval f)).sum / (2:ℝ)^k

theorem exact_prediction {k : ℕ} (s : Sample k) (h : Projected a jobs ys k)
    (len : (jobs k s).length ≤ 2^k) (size : (ys k s).length ≤ 2^k)
    (e : labels k s = (ys k s).map tag) :
    norm (fun l t => Plan.copies (labels l t) r i) k s =
      prediction a jobs (tagTest tag r i) k s +
      (noise a jobs ys (tagTest tag r i) (tag_bound _ _ _)).value k s := by
  rw [noise_price _ _ _ _ _ h]
  unfold prediction norm units
  dsimp only
  rw [e,copy_price]
  simp only [residual,centred,sum_sub_distrib]
  rw [padded _ _ size]
  unfold quote
  rw [← padded _ _ len]
  unfold charge
  ring

def copies_update
    (projects : ∀ᶠ k in atTop, Projected a jobs ys k)
    (lengths : ∀ᶠ k in atTop, ∀ s, (jobs k s).length ≤ 2^k ∧ (ys k s).length ≤ 2^k)
    (eqs : ∀ᶠ k in atTop, ∀ s, labels k s = (ys k s).map tag) :
    Update (norm (fun k s => Plan.copies (labels k s) r i))
      (prediction a jobs (tagTest tag r i)) where
  noise := noise a jobs ys _ (tag_bound tag r i)
  round := 0
  budget := by
    filter_upwards [projects,lengths,eqs] with k h g e
    intro s
    rw [exact_prediction a jobs ys tag r i labels s h (g s).1 (g s).2 (e s)]
    simp

def update_of_prediction {x : Count}
    (projects : ∀ᶠ k in atTop, Projected a jobs ys k)
    (lengths : ∀ᶠ k in atTop, ∀ s, (jobs k s).length ≤ 2^k ∧ (ys k s).length ≤ 2^k)
    (eqs : ∀ᶠ k in atTop, ∀ s, labels k s = (ys k s).map tag)
    (hx : ∀ᶠ k in atTop, ∀ s, prediction a jobs (tagTest tag r i) k s = x k s) :
    Update (norm (fun k s => Plan.copies (labels k s) r i)) x := by
  let u := copies_update a jobs ys tag r i labels projects lengths eqs
  refine ⟨u.noise,u.round,?_⟩
  filter_upwards [u.budget,hx] with k h e
  intro s
  rw [← e s]
  exact h s

end Task
end
end HeapBounds.Upper

#print axioms HeapBounds.Upper.Task.update_of_prediction
