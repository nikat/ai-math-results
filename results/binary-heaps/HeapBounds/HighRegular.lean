import HeapBounds.HighProjection

/-!
# Ordinary low outputs on the support of the 31-key population

A pending state inside a 31-key group could change the probability that
the other child is chosen. The first 31-key fills never create this state.
-/
namespace HeapBounds.Truncation.Concrete.Count.High
open Boundary
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 800000
set_option Elab.async false

namespace Support

theorem same (p : Prob) : p.combine 1 1 = 1 := by simp [Prob.combine]

theorem known (x : fifteen.Directed) : regular (.inl x) = 1 := by
  change (thirtyOne.knownL true x).out.eval (fun _ => 1) = 1
  exact Dist.const _ _

theorem plain (x y : fifteen.S) : regular (fifteen.unknown x y) = 1 := by
  change (Step.mix Prob.half (fifteen.orderedL true x y)
    (fifteen.orderedL true y x)).out.eval (fun _ => 1) = 1
  exact Dist.const _ _

def fill (t : fifteen.Directed) := (fill31 t).eval regular

theorem guard (b : Bool) (x : fifteen.Known) (y : fifteen.S) :
    fill (.e b x y) = 1 := by
  let j := (fifteen.J true x).out
  let k := (fifteen.K true x).out
  let g := j.eval (fun z => regular (.inl (.e b z y)))
  cases b
  · change (Prob.reciprocal 31).combine g ((Prob.reciprocal 30).combine g
      (k.eval (fun z => regular (.inl (.d z y))))) = 1
    simp only [g,known,Dist.const,same]
  · change (Prob.reciprocal 31).combine g ((Prob.reciprocal 30).combine g
      ((Prob.reciprocal 15).combine (j.eval (fun z => regular (.inl (.d y (.inl z)))))
        (k.eval (fun z => regular (.inl (.d y z)))))) = 1
    simp only [g,known,Dist.const,same]

theorem directed (x : fifteen.Known) (y : fifteen.S) : fill (.d (.inl x) y) = 1 := by
  change (Prob.reciprocal 31).combine
    ((fifteen.high true (.inl x)).out.eval (fun z => regular (.inl (.d z y))))
    ((fifteen.knownL true x).out.eval (fun z => regular (fifteen.unknown z y))) = 1
  simp only [known,plain,Dist.const,same]

theorem unknown (x y : seven.S) (z : fifteen.S) : fill (.d (seven.unknown x y) z) = 1 := by
  let high := (fifteen.high true (seven.unknown x y)).out
  let low : Dist fifteen.S := (Step.mix Prob.half (seven.orderedL true x y) (seven.orderedL true y x)).out
  change (Prob.reciprocal 31).combine (high.eval (fun w => regular (.inl (.d w z))))
    (low.eval (fun w => regular (fifteen.unknown w z))) = 1
  simp only [known,plain,Dist.const,same]

theorem input (i : ℕ) (z : fifteen.S) : fill (.d (code i) z) = 1 := by
  unfold Boundary.code
  dsimp only
  by_cases h : i < 25
  · erw [ite_eq_left h]
    apply unknown
  · erw [ite_eq_right h]
    apply directed

theorem T (y : fifteen.S) : (onT y).eval regular = 1 := by
  let f := fun x => fill (.d x y)
  let g := fun x => fill (.e false x y)
  let h := (Prob.reciprocal 7).combine (f (seven.unknown (sevenOf 0) (sevenOf 2)))
    ((Prob.reciprocal 3).combine (f (seven.unknown (Marginal.un d u) (sevenOf 2)))
      (f (seven.unknown (sevenOf 2) (sevenOf 2))))
  change (Prob.reciprocal 30).combine ((fifteen.J false held).out.eval g)
    (Prob.half.combine h h) = _
  simp only [g,h,f,guard,unknown,Dist.const,same]

theorem U (x : fifteen.Known) (y : fifteen.S) (b : Bool)
    (h : ∀ z, fill (.d y z) = 1) : (onU x y b).eval regular = 1 := by
  let high := (fifteen.J b x).out
  let low := (fifteen.K b x).out
  change (Prob.reciprocal 30).combine (high.eval fun z => fill (.e true z y))
    ((Prob.reciprocal 15).combine (high.eval fun z => fill (.d y (.inl z)))
      (low.eval fun z => fill (.d y z))) = 1
  simp only [h,guard,Dist.const,same]

theorem orient (i j : ℕ) : (orientation i j).eval regular = 1 := by
  unfold orientation
  dsimp only
  split <;> apply U <;> apply directed

theorem single (c : ℕ) : (heldOutput c).eval regular = 1 := by
  let i := c%25/5
  let j := c%5
  let alt := if c = 18 then onU held (code c) true
    else if c < 25 then Dist.mix Prob.half (orientation i j) (orientation j i)
    else orientation i j
  have ha : alt.eval regular = 1 := by
    unfold alt
    split
    · apply U
      exact input c
    · split
      · change Prob.half.combine ((orientation i j).eval regular)
          ((orientation j i).eval regular) = 1
        rw [orient,orient,same]
      · apply orient
  change (Prob.ratio 14 29 (by decide)).combine ((onT (code c)).eval regular)
    (alt.eval regular) = 1
  rw [ha,T,same]

theorem pair (i j : ℕ) : (normalPair i j).eval regular = 1 := by
  change Prob.half.combine (fill (.d (code i) (code j))) (fill (.d (code j) (code i))) = 1
  rw [input,input,same]

theorem law : law31.eval regular = 1 := by
  have e : ∀ t, (output t).eval regular = 1 := by
    intro t
    cases t
    · apply single
    · apply pair
    · apply pair
  change token.eval (fun t => (output t).eval regular) = 1
  rw [funext e,Dist.const]

end Support

theorem regular_mean : residual.eval regular = 1 := by
  have h := conserve regular
  have hk (x : thirtyOne.Known) : regular (.inl x) = 1 := Support.known x
  simp only [Support.law,hk,Dist.const] at h
  linarith

end
end HeapBounds.Truncation.Concrete.Count.High

#print axioms HeapBounds.Truncation.Concrete.Count.High.regular_mean
