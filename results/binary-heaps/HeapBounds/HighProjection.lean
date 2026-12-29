import HeapBounds.HighSplit
import HeapBounds.ScoreKernel

/-!
# The projected ordinary high price

The untouched child can receive the high continuation only in the
ordinary orientation. In the residual pair its coefficient is the
probability of a nonpending low output times 31/63. In the matched
pair the untouched left block has the same high increments as the
fixed anchor.
-/
namespace HeapBounds.Truncation.Concrete.Count.High
open Boundary Execute
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 600000
set_option Elab.async false

open Closing (F knownF no_debt)

def normal : thirtyOne.S ⊕ thirtyOne.Pending → ℝ
  | .inl _ => 1
  | .inr _ => 0

def regular (x : thirtyOne.S) := (thirtyOne.low true x).out.eval normal

theorem returned (n : ℕ) (y : thirtyOne.S) (z : thirtyOne.S ⊕ thirtyOne.Pending) :
    price (n+1) (thirtyOne.returned y z) =
      price (n+1) (thirtyOne.returned Closing.fixed z) + F y + (extra (n+1) y/2)*normal z := by
  cases z with
  | inl t =>
    change price (n+1) (both t y) = price (n+1) (both t Closing.fixed) + F y + (extra (n+1) y/2)*1
    rw [price_both n t y,price_both n t Closing.fixed,no_debt,extra]
    ring
  | inr p =>
    rw [normal,mul_zero,add_zero]
    exact price_wait (n+1) p y

theorem d_split (n : ℕ) (x y : thirtyOne.S) :
    D (n+1) x y = D (n+1) x Closing.fixed + F y + (31/63)*regular x*extra (n+1) y := by
  let a := (thirtyOne.high true x).out
  let b := (thirtyOne.low true x).out
  let h (w : thirtyOne.S) := a.eval fun z => price (n+1) (dir z w)
  let l (w : thirtyOne.S) := b.eval fun z => price (n+1) (thirtyOne.returned w z)
  have e (z : thirtyOne.S ⊕ thirtyOne.Pending) := returned n y z
  have hl : l y = l Closing.fixed + F y + (extra (n+1) y/2)*regular x := by
    change b.eval (fun z => price (n+1) (thirtyOne.returned y z)) = _
    rw [funext e,Dist.add,Dist.add,Dist.const,Dist.mul]
    rfl
  change (Prob.reciprocal 63).combine (h y) (l y) =
    (Prob.reciprocal 63).combine (h Closing.fixed) (l Closing.fixed)+F y+(31/63)*regular x*extra (n+1) y
  rw [hl]
  simp only [h,price_dir,no_debt,Dist.add,Dist.const,Prob.combine,Prob.reciprocal]
  push_cast
  ring

theorem a_split (n : ℕ) (x : thirtyOne.Known) (y : thirtyOne.S) :
    E n false x y = E n false x Closing.fixed + F y := by
  let v := (thirtyOne.J true x).out
  let w := (thirtyOne.K true x).out
  let h (o : thirtyOne.S) := v.eval fun z => price n (guard false z o)
  let l (o : thirtyOne.S) := w.eval fun z => price n (dir z o)
  let a (o : thirtyOne.S) := (Prob.reciprocal 63).combine (h o)
    ((Prob.reciprocal 62).combine (h o) (l o))
  change a y = a Closing.fixed+F y
  simp only [a,h,l,price_guard,price_dir,Dist.add,Dist.const,no_debt,Closing.shift,add_zero]

theorem b_split (n : ℕ) (x : thirtyOne.Known) (y : thirtyOne.S) :
    E n true x y = E n true x Closing.fixed + F y + (61/63)*extra n y := by
  let v := (thirtyOne.J true x).out
  let w := (thirtyOne.K true x).out
  let h (o : thirtyOne.S) := v.eval fun z => price n (guard true z o)
  let m (o : thirtyOne.S) := v.eval fun z => price n (dir o (.inl z))
  let l (o : thirtyOne.S) := w.eval fun z => price n (dir o z)
  let a (o : thirtyOne.S) := (Prob.reciprocal 63).combine (h o)
    ((Prob.reciprocal 62).combine (h o) ((Prob.reciprocal 31).combine (m o) (l o)))
  change a y = a Closing.fixed+F y+(61/63)*extra n y
  simp only [a,h,m,l,price_guard,price_dir,Dist.add,Dist.const,no_debt,extra,
    Prob.combine,Prob.reciprocal]
  push_cast
  ring

theorem matched (n : ℕ) (l r : fifteen.Directed) (h : left31 (.inl l) = true) :
    (selected (l,r)).eval (price (n+1)) =
      (1/2)*((30/61)*(E (n+1) false l Closing.fixed+knownF r) +
        (31/61)*(E (n+1) true r Closing.fixed+knownF l))+
      (1/2)*(D (n+1) (.inl r) Closing.fixed+knownF l) := by
  let k := n+1
  change Prob.half.combine ((Prob.ratio 30 61 (by decide)).combine
    (E k false l (.inl r)) (E k true r (.inl l))) (D k (.inl r) (.inl l)) = _
  erw [a_split k l (.inl r),b_split k r (.inl l),d_split n (.inl r) (.inl l),left_extra k l h]
  simp only [knownF,k,Prob.half,Prob.reciprocal,Prob.combine,Prob.ratio]
  push_cast
  ring

def selectedMean (n : ℕ) :=
  (1/2)*((30/61)*(leftSide.eval (fun l => E n false l Closing.fixed)+rightSide.eval knownF) +
    (31/61)*(rightSide.eval (fun r => E n true r Closing.fixed)+leftSide.eval knownF)) +
    (1/2)*(rightSide.eval (fun r => D n (.inl r) Closing.fixed)+leftSide.eval knownF)

theorem left_agree (f g : thirtyOne.Known → ℝ)
    (he : ∀ t, left31 (.inl t) = true → f t = g t) :
    leftSide.eval f = leftSide.eval g := by
  rw [← sub_eq_zero,← Dist.sub]
  apply Marginal.left_const
  intro x h
  exact sub_eq_zero.mpr (he x h)

theorem matched_mean (n : ℕ) :
    leftSide.eval (fun l => rightSide.eval fun r => (selected (l,r)).eval (price (n+1))) =
    selectedMean (n+1) := by
  let k := n+1
  let reduced (l r : thirtyOne.Known) :=
    (1/2)*((30/61)*(E k false l Closing.fixed+knownF r) +
      (31/61)*(E k true r Closing.fixed+knownF l))+
    (1/2)*(D k (.inl r) Closing.fixed+knownF l)
  have e : leftSide.eval (fun l => rightSide.eval fun r => (selected (l,r)).eval (price k)) =
      leftSide.eval (fun l => rightSide.eval (reduced l)) := by
    apply left_agree
    intro l h
    apply congrArg rightSide.eval
    funext r
    exact matched n l r h
  rw [e]
  simp only [reduced,k,Dist.mul,Dist.add,Dist.const,selectedMean]

def restMean (n : ℕ) :=
  residual.eval (fun x => D n x Closing.fixed) + residual.eval F +
    (31/63)*residual.eval regular*(residual.eval (up n)-up n Closing.fixed-residual.eval F)

theorem rest_mean (n : ℕ) :
    residual.eval (fun x => residual.eval fun y => D (n+1) x y) = restMean (n+1) := by
  have e (x : thirtyOne.S) : residual.eval (fun y => D (n+1) x y) =
      D (n+1) x Closing.fixed+residual.eval F+
        (31/63)*regular x*residual.eval (extra (n+1)) := by
    conv_lhs => rw [funext (d_split n x)]
    simp only [Dist.mul,Dist.add,Dist.const]
  have hx : residual.eval (extra (n+1)) =
      residual.eval (up (n+1))-up (n+1) Closing.fixed-residual.eval F := by
    change residual.eval (fun y => up (n+1) y - up (n+1) Closing.fixed - F y) = _
    rw [Dist.sub,Dist.sub,Dist.const]
  rw [funext e]
  simp only [hx,Dist.add,Dist.mul,Dist.scale_right,Dist.const,restMean]

theorem ordinary (n : ℕ) :
    plainCost law63 (word (n+1)) = (4/315)*selectedMean (n+1)+(311/315)*restMean (n+1) := by
  change (Prob.ratio 4 315 (by decide)).combine
    (leftSide.eval (fun l => rightSide.eval fun r => (selected (l,r)).eval (price (n+1))))
    (residual.eval (fun x => residual.eval fun y => D (n+1) x y)) = _
  rw [matched_mean,rest_mean]
  simp only [Prob.ratio,Prob.combine]
  push_cast
  ring

end
end HeapBounds.Truncation.Concrete.Count.High

