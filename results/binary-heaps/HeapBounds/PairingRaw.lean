import HeapBounds.PairingValue
import HeapBounds.NavRate
import HeapBounds.SortingPrior

/-! A physical charge can be invoiced from the canonical labels
if it is invariant under normalizing each of the two inputs.
A deferred parcel has no payable active position. -/
namespace HeapBounds.Upper.Wake.Policy
open Inventory Inventory.Lower Inventory.Lower.Sorting Inventory.Pairing
open Truncation Truncation.Concrete Transition Exposure
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option Elab.async false
set_option pp.maxSteps 4000

variable {s : Shelf} (p : Policy s) (d : ℕ) (o : OrderLaw s.live.a)

def Stable (f : s.live.a.S → s.live.a.S → ℝ) :=
  ∀ x y, f (o.normal x) (o.normal y) = f x y

theorem raw_normal {g l w : s.live.a.S → s.live.a.S → ℝ} (hg : Stable o g)
    (hl : Stable o l) (hw : Stable o w) {u : s.live.a.S} {test : s.live.a.S → Bool}
    (z : Duo (Row s (d+1))) (hz : Duo.Allowed test (Duo.map (Row.label o.normal u) z)) :
    rawRate d g l w z = Duo.rate g l w (Duo.map (Row.label o.normal u) z) := by
  rcases z with ⟨b,x,y⟩
  unfold Stable at hg hl hw
  cases b <;> cases x <;> cases y <;>
    simp [Duo.Allowed,Duo.map,Row.label,Duo.rate,Plan.halfPrice,rawRate,hg,hl,hw] at hz ⊢


variable [Fintype s.live.a.S] [LinearOrder s.live.a.S]
    {P : Plan s.live.a.S} {k : ℕ} {σ : Sample k} {test : s.live.a.S → Bool}
    {xs : List (Row s (d+1))} {u : s.live.a.S}
    (h : P.Ready k σ (Row.label o.normal u) test xs) (he : Even xs.length)

theorem scale_list {β : Type} (f : β → ℝ) (ys : List β) :
    32 * (ys.map f).sum = (ys.map fun z => 32 * f z).sum := by
  induction ys with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,mul_add,ih]

include h he in
theorem invoice {g l w : s.live.a.S → s.live.a.S → ℝ} (hg : Stable o g)
    (hl : Stable o l) (hw : Stable o w) :
    let ys := P.arrange k (Row.label o.normal u) test xs
    32 * (ys.map (rawRate d g l w)).sum / (2:ℝ)^k = P.predicted g l w k σ := by
  dsimp only
  rw [← Plan.Ready.invoice h he, scale_list]
  refine congrArg (fun ys : List ℝ => ys.sum / (2:ℝ)^k) (List.map_congr_left ?_)
  intro z hz
  rw [raw_normal d o hg hl hw z (Plan.Ready.allowed h he z hz)]

end
end HeapBounds.Upper.Wake.Policy
