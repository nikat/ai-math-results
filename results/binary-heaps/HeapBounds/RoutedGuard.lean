import HeapBounds.RoutedPairs

/-! The price of each guarded comparison is additive in the two
selected sides at every height, including every ordinary ancestor. -/
namespace HeapBounds.Inventory.Routed
open Truncation Truncation.Routing Truncation.Concrete Filter Finset
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option Elab.async false


variable {n v c p k : ℕ} (a : Level n v c p) (ne : IsEmpty a.Pending)
  (hn : 1 < n) (hv : v+2+1 ≤ visitBound k) (hc : ((c+c+p:ℕ):ℝ) ≤ finishBound k)
  (phase : Guard.Phase)

def pay (t : a.Pair) (K : ℕ) :=
  iter k (a.switchAt ne hv hc (Dist.point t) phase).diff (K-1-k) []

include hn in
theorem table (d : Concrete.Dist a.Pair) (w : Word) :
    d.eval (fun t => (a.switchAt ne hv hc (Dist.point t) phase).diff w) =
      (a.switchAt ne hv hc d phase).diff w := by
  simp only [a.diff ne hn hv hc,Guard.eval_prepare,Guard.change_separate,
    Dist.exchange,Dist.add,Dist.const]
  rfl

include hn in
theorem ideal (d : Concrete.Dist a.Pair) (r : ℝ) (K : ℕ) :
    changeSeq (a.switchAt ne hv hc d phase) r (K-1) =
      r * d.eval (fun x => pay a ne hv hc phase x K) := by
  unfold changeSeq pay
  rw [exchange_iter d k (fun t => (a.switchAt ne hv hc (Dist.point t) phase).diff)]
  simp only [table a ne hn hv hc]

include hn in
theorem separate : Rectangle (pay a ne hv hc phase) := by
  intro x y b K
  rw [← sub_eq_iff_eq_add']
  unfold pay
  rw [← sub_iter,← sub_iter]
  have h :
      (fun w => (a.switchAt ne hv hc (Dist.point (x,y)) phase).diff w -
        (a.switchAt ne hv hc (Dist.point (x,b)) phase).diff w) =
      (fun w => (a.switchAt ne hv hc (Dist.point (b,y)) phase).diff w -
        (a.switchAt ne hv hc (Dist.point (b,b)) phase).diff w) := by
    funext w
    have L (i j) : a.selectedPrice ne (Dist.point (i,j)) false = a.pay ne (.inl i) := rfl
    have R (i j) : a.selectedPrice ne (Dist.point (i,j)) true = a.pay ne (.inl j) := rfl
    simp only [a.diff ne hn hv hc,L,R]
    cases phase <;> cases letters w <;> simp only [Guard.charge,Guard.change_separate] <;> ring
  exact congrArg (fun f => iter k f (K-1-k) []) h

variable [Fintype a.Known] [DecidableEq a.Known]

def guardMix (hn : 1 < n) (hk : k ≤ 50) (b : a.Known) (A : Joint a.Known)
    (d : Concrete.Dist a.Pair) (r : ℝ) (f : Marginals A d r)
    {actual : ℕ → ℝ} (pool : Count) (m : ℝ)
    (h : ∀ᶠ K in atTop, actual K = bill A (pay a ne hv hc phase) K) :
    Mix actual (changeSeq (a.switchAt ne hv hc d phase) r) pool m := by
  have pos : 0 ≤ wordBound k (Level.index phase) := by unfold wordBound; positivity
  exact paired A d r b _ (separate a ne hn hv hc phase) f
    (wordBound k (Level.index phase) + 2*((visitBound k:ℝ)+finishBound k+Level.index phase))
    (by positivity) (fun i K => diff_bound _ hk _) pool m h
    (Eventually.of_forall (ideal a ne hn hv hc phase d r))

end
end HeapBounds.Inventory.Routed
