import HeapBounds.RoutedGuard
import HeapBounds.RoutedFinite
import HeapBounds.NumericalLimit

/-! At the 63-key boundary the ordinary continuation is a function of
one full state. A reservation uses the joint distribution of the two
children after the eligibility test and the prescribed orientation. -/
namespace HeapBounds.Inventory.Routed
open Truncation Truncation.Routing Truncation.Concrete Filter Finset
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option Elab.async false


open Boundary
open scoped Classical
set_option linter.concreteInstances false

def plain (x : layer5.S) (k : ℕ) := iter 5 (ordinary (Dist.point x)).total (k-1-5) []
def start (d : Concrete.Dist thirtyOne.Pair) : Switch 5 1 :=
  run5.first (by decide) (by norm_num [finishBound]) (thirtyOne.initial d)
def change (x : thirtyOne.Pair) (k : ℕ) := iter 5 (start (Dist.point x)).diff (k-1-5) []

theorem plain_bound (x : layer5.S) (k : ℕ) : |plain x k| ≤ 124 := by
  let a := ordinary (Dist.point x)
  have e := a.range []
  have w := cap a.per_visit (by positivity) 5 (k-1-5)
  unfold plain
  refine w.trans ?_
  rw [abs_of_nonneg e.1]
  norm_num [visitBound] at e ⊢
  linarith [e.2]

theorem plain_eq (d : Concrete.Dist layer5.S) (k : ℕ) :
    d.eval (fun x => plain x k) = iter 5 (ordinary d).total (k-1-5) [] := by
  unfold plain
  rw [exchange_iter d 5 (fun x => (ordinary (Dist.point x)).total)]
  have eq (u : Word) : d.eval (fun x => (ordinary (Dist.point x)).total u) =
      (ordinary d).total u := by
    simp only [Concrete.ordinary,run5.fromLaw_total (k:=5) (F:=51) (by decide) (by norm_num)]
    rfl
  simp only [eq]

theorem start_eq (d : Concrete.Dist thirtyOne.Pair) (w : Word) :
    d.eval (fun x => (start (Dist.point x)).diff w) = (start d).diff w := by
  simp only [start,Switch.diff,Machine.first,Visits.total,Machine.fromLaw,
    Machine.ledger,Step.price,Dist.sub,Dist.add,Dist.const]
  rfl

theorem change_eq (d : Concrete.Dist thirtyOne.Pair) (k : ℕ) :
    d.eval (fun x => change x k) = iter 5 (start d).diff (k-1-5) [] := by
  unfold change
  rw [exchange_iter d 5 (fun x => (start (Dist.point x)).diff)]
  simp only [start_eq]

local instance states : Fintype layer5.S := @Fintype.ofFinite _ pool_finite
local instance starts : Fintype thirtyOne.Pair := @Fintype.ofFinite _ first_finite

structure Initial (a b : ℕ → ℝ) where
  base : layer5.S → Inventory.Count
  switched : thirtyOne.Pair → Inventory.Count
  after : Follows base law63 (1/64)
  chosen : Follows switched first5 scale5
  baseline : ∀ᶠ K in atTop, a K = fixed (K-1) + bill base plain K
  first : ∀ᶠ K in atTop, b K = bill switched change K

variable {a b : ℕ → ℝ} (h : Initial a b)

def Initial.ordinaryMix : Mix a (continuation kernels) (fun _ _ => 1) 1 :=
  single h.base law63 (1/64) plain h.after 124 (by norm_num) plain_bound
    (fun k => fixed (k-1)) _ _ h.baseline (Eventually.of_forall fun k => by
      rw [plain_eq,continuation]
      change fixed _ + iter 5 (Concrete.ordinary law63).total _ [] / 64 = _
      ring)

def Initial.firstMix : Mix b kernels.series.firstFive (fun _ _ => 1) 1 :=
  single h.switched first5 scale5 change h.chosen
    (wordBound 5 1 + 2*((visitBound 5:ℝ)+finishBound 5+1)) (by unfold wordBound; positivity)
    (fun x k => diff_bound (start (Dist.point x)) (by decide) (k-1-5)) (fun _ => 0) _ _
    (by simpa only [zero_add] using h.first)
    (Eventually.of_forall fun k => by rw [zero_add,change_eq]; rfl)

end
end HeapBounds.Inventory.Routed
