import HeapBounds.SourceBins
import HeapBounds.SourceGuards

/-! Both contributions at the 63-key join factor into one-child
observations. The unexposed orientations have weight 31/63 each. -/
namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge
open Boundary TermCheck.PrefixData
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

def Free (e : Dist S31) :=
  ∀ f g : S31 → ℝ, (∀ x, right31 x = false → f x = g x) → e.eval f = e.eval g

private theorem left_same (f g : K31 → ℝ)
    (h : ∀ t, left31 (.inl t) = true → f t = g t) : leftSide.eval f = leftSide.eval g := by
  rw [← sub_eq_zero,← Dist.sub]
  exact Marginal.left_const _ _ (fun t ht => sub_eq_zero.mpr (h t ht))

private theorem free_left : Free (leftSide.map Sum.inl) := by
  intro f g h
  apply left_same (fun t => f (.inl t)) (fun t => g (.inl t))
  exact fun t ht => h _ (separate31 _ ht)

private theorem free_residual : Free residual := by
  intro f g h
  apply mul_left_cancel₀ (show (311:ℝ)/315 ≠ 0 by norm_num)
  rw [← residual_law,← residual_law]
  apply congrArg law31.eval
  funext x
  cases hx : right31 x
  · rw [h x hx]
  · simp [share,hx]

variable (f g : S31 → ℝ)

private theorem ordinary_d (x y : S31) :
    evalOrd .directed f g x y = 1/63 * (focus .directed f x * g y) := by
  have low (z : S31 ⊕ P31) : valueD f g (thirtyOne.returned y z) = 0 := by cases z <;> rfl
  change (Prob.reciprocal 63).combine
    ((thirtyOne.high true x).out.eval fun z => Dist.indicator Marginal.prefix31 z * f z * g y)
    ((thirtyOne.low true x).out.eval fun z => valueD f g (thirtyOne.returned y z)) = _
  simp only [low,Dist.const,Dist.scale_right,Prob.reciprocal,Prob.combine,mul_zero,add_zero]
  push_cast
  rfl

private theorem ordinary_u (s : Source) (hs : isDirected s = false)
    (x y : S31) (hy : right31 y = false) :
    evalOrd s f g x y = 31/63 * (thirtyOne.low true x).out.eval
      (fun z => terms s (focus s f) g z y) := by
  rw [evalOrd,undirAt s f g (by simp [hs])]
  change (Prob.reciprocal 63).combine
    ((thirtyOne.high true x).out.eval fun z =>
      Dist.indicator (filter s) (thirtyOne.dir z y) * (0:ℝ))
    ((thirtyOne.low true x).out.eval fun z =>
      valueU (filter s) (focus s f) g (thirtyOne.returned y z)) = _
  simp only [return_eq s _ _ _ _ hy,mul_zero,Dist.const,Dist.mul,Prob.combine,Prob.reciprocal]
  push_cast
  ring

def factor (s : Source) : ℝ := if isDirected s then 1/63 else 31/63

private theorem mean (s : Source) (d e : Dist S31) (h : Free e) :
    d.eval (fun x => e.eval (evalOrd s f g x)) =
    factor s * component s d e f g := by
  cases hs : isDirected s with
  | true =>
    have eq : s = .directed := by cases s <;> first | rfl | contradiction
    subst s
    change d.eval (fun x => e.eval fun y => evalOrd .directed f g x y) = _
    simp only [ordinary_d,Dist.mul,Dist.scale_right]
    rfl
  | false =>
    have eq (x : S31) : e.eval (evalOrd s f g x) =
        31/63 * e.eval (fun y => (thirtyOne.low true x).out.eval fun z =>
          terms s (focus s f) g z y) := by
      rw [← Dist.mul]
      apply h
      exact ordinary_u f g s hs x
    simp only [eq,Dist.mul,sum_terms s hs,factor,hs,Bool.false_eq_true,↓reduceIte]

private theorem matched (s : Source) :
    leftSide.eval (fun l => rightSide.eval fun r => (selected (l,r)).eval (valueAt s f g)) =
    1/2 * (factor s * component s (rightSide.map Sum.inl) (leftSide.map Sum.inl) f g) := by
  rw [← mean f g s _ _ free_left]
  have ex := Finite.left.exchange rightSide
    (fun l r => evalOrd s f g (.inl r) (.inl l))
  change _ = 1/2 * rightSide.eval (fun r => leftSide.eval fun l =>
    evalOrd s f g (.inl r) (.inl l))
  rw [← ex,← Dist.mul]
  apply left_same
  intro l hl
  rw [← Dist.mul]
  exact congrArg rightSide.eval (funext fun r => evalSelected s f g l r hl)

theorem joint (s : Source) (ho : s ≠ .oriented) (hs : s ≠ .safe) (f g : S31 → ℝ) :
    (projected s).eval (fun t => f t.1 * g t.2) * weight s =
    2 * component s (rightSide.map Sum.inl) (leftSide.map Sum.inl) f g +
    311 * component s residual residual f g := by
  let k : ℝ := if isDirected s then 315*63 else 315*63/31
  change (projected s).eval (test f g) * (k * prob s) = _
  rw [mul_comm k,← mul_assoc,uncondition f g s ho hs]
  change (Prob.ratio 4 315 (by decide)).combine
    (leftSide.eval (fun l => rightSide.eval fun r => (selected (l,r)).eval (valueAt s f g)))
    (residual.eval (fun x => residual.eval (evalOrd s f g x))) * k = _
  rw [matched,mean f g s _ _ free_residual]
  simp only [Prob.combine,Prob.ratio]
  push_cast
  unfold k factor
  cases isDirected s <;> simp only [Bool.false_eq_true,↓reduceIte] <;> ring

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge

#print axioms HeapBounds.Truncation.Concrete.Count.Serial.Edge.joint
