import HeapBounds.JoinHeld

/-!
# The ordinary root price for the concrete 31-key law
-/
namespace HeapBounds.Truncation.Concrete.Boundary.Join
open Inventory.Lower.ThirtyOne
open Marginal (di un s0 s1 s2 s3 s4)
open Series (d15 u15 d31 u31 node)
open Paid (H L)
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

theorem decode (c : ℕ) :
    code c = node (c%25/5) (c%5) (decide (c < 25)) := by
  by_cases h : c < 25 <;> simp [code,node,h,d15,u15] <;> rfl

theorem held_next (c : ℕ) : (heldOutput c).eval quote = heldNext c := by
  let i := c%25/5
  let j := c%5
  let alt := if c = 18 then onU held (code c) true
    else if c < 25 then Dist.mix Prob.half (orientation i j) (orientation j i)
    else orientation i j
  have hT : (14/29)*(onT (code c)).eval quote = firstT i j (decide (c < 25)) := by
    rw [decode]
    exact t_rate _ _ _
  have hU : (15/29)*alt.eval quote =
      if c = 18 then firstU i j true else if c < 25 then
        (firstU i j false+firstU j i false)/2 else firstU i j false := by
    unfold alt
    by_cases h : c = 18
    · subst c
      rw [ite_eq_left rfl,ite_eq_left rfl]
      exact skip_rate
    · have hi : i < 5 := by unfold i; omega
      have hj : j < 5 := by unfold j; omega
      rw [ite_eq_right h,ite_eq_right h]
      split
      · rw [← orient_rate _ _ hi hj,← orient_rate _ _ hj hi]
        simp only [Dist.mix,Prob.half,Prob.combine,Prob.reciprocal]
        push_cast
        ring
      · exact orient_rate _ _ hi hj
  change (Prob.ratio 14 29 (by decide)).combine ((onT (code c)).eval quote)
    (alt.eval quote) = _
  have h (x y : ℝ) : (Prob.ratio 14 29 (by decide)).combine x y =
      14/29*x+15/29*y := by
    simp only [Prob.ratio,Prob.combine]
    push_cast
    ring
  rw [h,hT,hU]
  rfl

theorem normal (i j : ℕ) : (normalPair i j).eval quote =
    Prob.half.combine (fill (.d (code i) (code j))) (fill (.d (code j) (code i))) := rfl

theorem pair_eval (i j : ℕ) (a : i < 5) (b : j < 5) :
    Prob.half.combine (fill (.d (node 2 3 true) (node i j true)))
      (fill (.d (node i j true) (node 2 3 true))) = pairNext i j := by
  have half (x y : ℝ) : Prob.half.combine x y = (x+y)/2 := by
    simp only [Prob.half,Prob.combine,Prob.reciprocal]
    push_cast
    ring
  rw [half,fill_node 2 3 true (by decide) (by decide),fill_node i j true a b,
    charge15,charge15,pairNext]

theorem ordinary_eval : law31.eval quote = Inventory.Lower.ThirtyOne.ordinary := by
  have mixed : (normalPair 13 18).eval quote = pairNext 3 3 := by
    rw [normal,decode,decode]
    exact pair_eval 3 3 (by decide) (by decide)
  have same : (normalPair 13 13).eval quote = pairNext 2 3 := by
    rw [normal,decode]
    exact pair_eval 2 3 (by decide) (by decide)
  rw [law31_eval,funext held_next,mixed,same,Inventory.Lower.ThirtyOne.ordinary]

end
end HeapBounds.Truncation.Concrete.Boundary.Join

#print axioms HeapBounds.Truncation.Concrete.Boundary.Join.ordinary_eval

