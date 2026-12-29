import HeapBounds.PairingExpense
import HeapBounds.SortingTotal

/-! Expected number of copies of a given label after one round.
The same row arrangement also pays the two correction terms. -/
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


variable [Fintype s.live.a.S] [LinearOrder s.live.a.S]
    {P : Plan s.live.a.S} {k : ℕ} {σ : Sample k} {test : s.live.a.S → Bool}
    {xs : List (Row s (d+1))} {u : s.live.a.S}
    (h : P.Ready k σ (Row.label o.normal u) test xs) (he : Even xs.length)

local instance (priority := high) : DecidableEq s.live.a.S := LinearOrder.toDecidableEq

variable {rs : List ℕ}
    (len : rs.length = (P.totalArrange k (Row.label o.normal u) test xs).length)

def collect (is : List (Input s d)) (f : Mark s → ℝ) :=
  (is.map (fun i => ((p.task d).law i).eval f)).sum

def kernel (g : s.live.a.Next → ℝ) (x y : s.live.a.S) :=
  vacancy s.live.a s.live.e x y g

omit [Fintype s.live.a.S] [LinearOrder s.live.a.S] in
theorem constant_kernel : kernel (s:=s) (fun _ => 0) = fun _ _ => 0 := by
  funext x y
  exact Dist.const _ _

include h he len in
theorem forecast (f : Kind → s.live.a.Next → ℝ)
    (hl : Stable o (kernel (s:=s) (f .left))) (hw : Stable o (kernel (s:=s) (f .keep))) :
    let ys := P.totalArrange k (Row.label o.normal u) test xs
    32 * p.collect d (rs.zip ys) (read f) / (2:ℝ)^k =
      (Stage.join (o:=o) P.active (f .left) k σ + Stage.join (o:=o) P.keep (f .keep) k σ) := by
  dsimp only
  let ys := P.totalArrange k (Row.label o.normal u) test xs
  let g := rawRate (s:=s) d (fun _ _ => 0) (kernel (s:=s) (f .left)) (kernel (s:=s) (f .keep))
  have e : p.collect d (rs.zip ys) (read f) = (ys.map g).sum := by
    change rs.length = ys.length at len
    conv_rhs => rw [← (zip_sides len).2,List.map_map]
    exact congrArg List.sum (List.map_congr_left fun ⟨r,z⟩ _ => p.law d r z f)
  have eq : ys = P.arrange k (Row.label o.normal u) test xs := Plan.total_eq h
  rw [e,eq]
  have a := invoice d o h he (show Stable o (fun _ _ => 0) from fun _ _ => rfl) hl hw
  dsimp only [Plan.predicted] at a
  rw [no_charge,zero_add] at a
  exact a

omit [Fintype s.live.a.S] [LinearOrder s.live.a.S] in
theorem stable_nil : Stable o (kernel (s:=s) fun _ => 0) := by
  rw [constant_kernel]
  exact fun _ _ => rfl

theorem zero_join (A : Batch s.live.a.S) :
    Stage.join (o:=o) A (fun _ => 0) k σ = 0 := by
  change 1/2 * charge true A A (kernel (s:=s) (fun _ => 0)) k σ = 0
  rw [constant_kernel,no_charge,mul_zero]

end
end HeapBounds.Upper.Wake.Policy

#print axioms HeapBounds.Upper.Wake.Policy.forecast
