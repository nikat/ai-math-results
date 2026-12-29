import HeapBounds.LowSplit

/-!
# Four marginal prices and the removed ordinary block

Only the two selected distributions appear in the correction.
All conditioned draws use the exact population denominators.
-/
namespace HeapBounds.Truncation.Concrete.Count.Low
open Boundary
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
set_option Elab.async false

namespace Pull

def aided (x : K31) : Part :=
  add (value (.inl x)) (mul (ratio 2 61 (by decide)) (finish (.inl x)))

def selected (b : Bool) (x : K31) : Part :=
  (Closing.top.toReady.vacant true (.e b x (.inl x))).run
    fun z => (Costed.base5.word sealed5 [.L] z).part

theorem aided_val (x : K31) : (aided x).val = shared x := by
  rw [aided,add_val,value_val,mul_val,ratio_val,finish_val,shared]
  push_cast
  rfl

theorem selected_val (b : Bool) (x : K31) : (selected b x).val = repeatE b x := by
  rw [selected,Exact.ok]
  let d := (unsealed.vacant true (.e b x (.inl x))).out
  apply congrArg d.eval
  funext z
  exact (Costed.base5.word sealed5 [.L] z).valid.trans (quote z)

def removed (x : K31) := ordinary (.inl x)

theorem selected_price {d : Dist K31} (v : Exact d) (b : Bool)
    (i j : ℕ) (hp : 0 < j) (h : check (v.run (selected b)) i j = true) :
    d.eval (repeatE b) = (i:ℝ)/j := by
  have e := checked h hp
  simp only [v.ok,selected_val] at e
  exact e

theorem aided_price {d : Dist K31} (v : Exact d) (i j : ℕ) (hp : 0 < j)
    (h : check (v.run aided) i j = true) : d.eval shared = (i:ℝ)/j := by
  have e := checked h hp
  simp only [v.ok,aided_val] at e
  exact e

theorem removed_price (i j : ℕ) (hp : 0 < j)
    (h : check (Finite.left.run removed) i j = true) :
    leftSide.eval (fun x => twin (.inl x)) = (i:ℝ)/j := by
  have e := checked h hp
  simp only [Exact.ok,removed,ordinary_val] at e
  exact e

end Pull

theorem left_guard : leftSide.eval (repeatE false) = 341991427/59535000 := by
  simpa only [Nat.cast_ofNat] using Pull.selected_price Finite.left false
    341991427 59535000 (by decide) (by decide +kernel)

theorem right_guard : rightSide.eval (repeatE true) = 420851536232/207397614375 := by
  simpa only [Nat.cast_ofNat] using Pull.selected_price Finite.right true
    420851536232 207397614375 (by decide) (by decide +kernel)

theorem left_aided : leftSide.eval shared = 43/9 := by
  simpa only [Nat.cast_ofNat] using Pull.aided_price Finite.left
    43 9 (by decide) (by decide +kernel)

theorem right_aided : rightSide.eval shared = 25322498447/12955713750 := by
  simpa only [Nat.cast_ofNat] using Pull.aided_price Finite.right
    25322498447 12955713750 (by decide) (by decide +kernel)

theorem left_direct : leftSide.eval (fun x => twin (.inl x)) = 13087007/1984500 := by
  simpa only [Nat.cast_ofNat] using Pull.removed_price
    13087007 1984500 (by decide) (by decide +kernel)

theorem exact_correction : correction = 8738095/217655991 := by
  rw [correction,left_guard,right_guard,left_aided,right_aided,left_direct]
  norm_num

end
end HeapBounds.Truncation.Concrete.Count.Low

#print axioms HeapBounds.Truncation.Concrete.Count.Low.exact_correction
