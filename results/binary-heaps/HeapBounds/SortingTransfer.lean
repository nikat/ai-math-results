import HeapBounds.SortingFollowing

/-! Selection by role must occur before the normalization of the
output mark. A null mark and a retired parcel have zero weight in
all three continuing pools. -/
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


def Admissible (k : ℕ) (σ : Sample k) : Prop :=
  r.P.Ready k σ (Row.label r.o.normal r.fallback) r.test (xs k σ) ∧
  Even (xs k σ).length ∧
  ((rs k).take (2^(d k))).length = (r.pairs (d k) k (xs k σ)).length ∧
  (r.work d rs xs k σ).length ≤ 2^k/32

variable [LinearOrder s.live.a.Next]
local instance (priority := high) : DecidableEq s.live.a.Next := LinearOrder.toDecidableEq

omit [LinearOrder s.live.a.S] in
theorem watch_test (j : Role) (h : j ≠ .retired) (i : s.live.a.Next) :
    Task.tagTest (r.p.nextLabel r.o.up.normal fallback) j i =
      read (r.p.watch r.o (point i) j) := by
  funext m
  rcases m with _|⟨u,t⟩
  · simp [Task.tagTest,nextLabel,Policy.read,Ne.symm h]
  · unfold Task.tagTest
    simp only [nextLabel,rawLabel,Policy.read,watch,observe,OrderLaw.output,point]
    split_ifs <;> simp_all <;> grind



def transfer (j : Role) (h : j ≠ .retired) (i : s.live.a.Next) {x : Count}
    (valid : ∀ᶠ k in atTop, ∀ σ, r.Admissible d rs xs k σ)
    (proj : ∀ᶠ k in atTop, Task.Projected (r.tasks d) (r.work d rs xs) (r.readings d rs xs) k)
    (law : ∀ k σ, r.Admissible d rs xs k σ →
       32 * r.p.collect (d k) (r.work d rs xs k σ) (read (r.p.watch r.o (point i) j)) /
         (2:ℝ)^k = x k σ) :
    Update (norm (fun k σ => Plan.copies (r.labels d rs xs fallback k σ) j i)) x := by
  apply Task.update_of_prediction (r.tasks d) (r.work d rs xs) (r.readings d rs xs)
    (r.p.nextLabel r.o.up.normal fallback) j i _ proj
  · filter_upwards [valid] with k h
    intro σ
    rw [r.reading_size]
    exact and_self_iff.mpr ((h σ).2.2.2.trans (Nat.div_le_self _ _))
  · filter_upwards [valid] with k h
    intro σ
    exact r.labels_eq d rs xs fallback (h σ).2.2.2
  · rw [r.watch_test fallback j h i]
    filter_upwards [valid] with k h
    intro σ
    exact law k σ (h σ)

end
end HeapBounds.Upper.Wake.Rule

#print axioms HeapBounds.Upper.Wake.Rule.transfer
