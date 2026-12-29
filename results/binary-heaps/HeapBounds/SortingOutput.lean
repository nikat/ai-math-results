import HeapBounds.SortingTransfer

/-! Produce the next inventory and all the update laws from the
same physical rows. The first-pass supplementary class disappears
at all higher stages. -/
namespace HeapBounds.Upper.Wake.Rule
open Inventory Inventory.Lower Inventory.Lower.Sorting Inventory.Pairing
open Truncation Truncation.Concrete Transition Policy Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
set_option Elab.async false

variable {s : Shelf} [Fintype s.live.a.S] [LinearOrder s.live.a.S]
    (r : Rule s) (d : ℕ → ℕ) (rs : ℕ → List ℕ)
    (xs : ∀ k, Sample k → List (Row s (d k + 1)))
    (fallback : s.live.a.Next)


variable [Fintype s.live.a.Next] [LinearOrder s.live.a.Next]
local instance (priority := high) : DecidableEq s.live.a.Next := LinearOrder.toDecidableEq

def output (h : r.p.Consistent r.o)
    (valid : ∀ᶠ k in atTop, ∀ σ, r.Admissible d rs xs k σ)
    (proj : ∀ᶠ k in atTop, Task.Projected (r.tasks d) (r.work d rs xs) (r.readings d rs xs) k) :
    Stage.Output r.o r.P (r.higher d rs xs fallback) r.p.q where
  none _ _ _ := rfl
  left i := r.transfer d rs xs fallback .left (by decide) i valid proj
    (fun _ _ a => r.p.left_count _ r.o a.1 a.2.1 a.2.2.1 (point i))
  right i := r.transfer d rs xs fallback .right (by decide) i valid proj
    (fun _ _ a => r.p.right_count _ r.o a.1 a.2.1 a.2.2.1 (point i))
  kept i := r.transfer d rs xs fallback .keep (by decide) i valid proj
    (fun _ _ a => r.p.keep_count _ r.o a.1 a.2.1 a.2.2.1 h (point i))

end
end HeapBounds.Upper.Wake.Rule

#print axioms HeapBounds.Upper.Wake.Rule.output
