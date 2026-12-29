import HeapBounds.ScoreRollRows

/-! The last score bin is recovered by subtraction. All initial low
calls are regular, and the reserved right-hand class is exactly the
class already measured for the adaptive calculation. -/
namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge.ScoreRoll
open Boundary
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option Elab.async false


theorem eval_sum {α : Type} (d : Dist α) (n : ℕ) (f : α → ℕ → ℝ) :
    d.eval (fun x => ∑ i ∈ Finset.range n, f x i) =
      ∑ i ∈ Finset.range n, d.eval (fun x => f x i) := by
  induction n with
  | zero => simp [Dist.const]
  | succ n ih => simp only [Finset.sum_range_succ,Dist.add,ih]

theorem all_slots (f : S31 → ℝ) (x : S31) :
    (∑ i ∈ Finset.range 11, slot i f x) = f x := by
  have h : min 10 (score31 x) ∈ Finset.range 11 :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _))
  rw [Finset.sum_eq_single_of_mem _ h]
  · simp [slot]
  · intro i _ hi
    simp [slot,Ne.symm hi]

theorem all_bins (d : Dist S31) (f : S31 → ℝ) :
    (∑ i ∈ Finset.range 11, bin d i f) = d.eval f :=
  (eval_sum d 11 (fun x i => slot i f x)).symm.trans (congrArg d.eval (funext (all_slots f)))

def accepted (f : S31 → ℝ) (z : S31 ⊕ P31) :=
  ∑ i ∈ Finset.range 11, receive i f z

theorem accepted_eq (f : S31 → ℝ) (y : S31) :
    accepted f (.inl y) = f y - Adaptive.taken (Hist.lift f) (.inl y) := by
  cases h : right31 y
  · simp [accepted,receive,Adaptive.taken,Adaptive.gated,h,all_slots]
  · simp [accepted,receive,Adaptive.taken,Adaptive.gated,h]
    cases y
    · simp [Hist.lift,asKnown]
    · contradiction

def ready : S31 → Bool
  | .inr (.q _ _) => false
  | _ => true

def credit (f : S31 → ℝ) (x : S31) :=
  (thirtyOne.low true x).out.eval (accepted f)

theorem credit_eq (f : S31 → ℝ) (x : S31) (h : ready x = true) :
    credit f x = advance f 1 x - Adaptive.loser (Hist.lift f) x := by
  have e (d : Dist S31) :
      d.eval (fun y => accepted f (.inl y)) =
        d.eval f - d.eval (fun y => Adaptive.taken (Hist.lift f) (.inl y)) := by
    rw [funext (accepted_eq f),Dist.sub]
  rcases x with t|(⟨a,b⟩|⟨p,b⟩)
  · exact e (thirtyOne.knownL true t).out
  · exact e (Step.mix Prob.half (fifteen.orderedL true a b) (fifteen.orderedL true b a)).out
  · contradiction

theorem all_low (d : Dist S31) (f : S31 → ℝ) :
    (∑ i ∈ Finset.range 11, lowBin d i f) = d.eval (credit f) := by
  rw [show credit f = fun x => (thirtyOne.low true x).out.eval (fun z =>
    ∑ i ∈ Finset.range 11, receive i f z) by rfl]
  simp only [lowBin,eval_sum]

theorem eval_credit (f : S31 → ℝ) (s : Hist.Rows) (h : s.all (fun p => ready p.1) = true) :
    Hist.eval (credit f) s =
    Hist.eval (advance f 1) s - Hist.eval (Adaptive.loser (Hist.lift f)) s := by
  induction s with
  | nil => simp [Hist.eval]
  | cons a s ih =>
    rcases a with ⟨x,n⟩
    simp only [List.all_cons,Bool.and_eq_true] at h
    simp only [Hist.eval,credit_eq _ _ h.1,ih h.2]
    ring

theorem value_credit (f : S31 → ℝ) (g : Hist.Group)
    (h : (Hist.rows g).all (fun p => ready p.1) = true) :
    Hist.value g (credit f) = Hist.value g (advance f 1) -
      Hist.value g (Adaptive.loser (Hist.lift f)) := by
  have hs : 0 < Hist.size g := by cases g <;> decide
  apply mul_left_cancel₀ (show (Hist.size g:ℝ) ≠ 0 by positivity)
  rw [mul_sub,Hist.formula,Hist.formula,Hist.formula,eval_credit f _ h]

def total (c : Kind) (f : S31 → ℝ) : ℝ :=
  match c with
  | .left => Hist.value .left f
  | .rest => Hist.value .rest f
  | .rightLow => Hist.value .right (advance f 1) - Hist.value .opened f
  | .restLow => Hist.value .rest (advance f 1) - Hist.value .loser f

set_option maxRecDepth 120000 in
theorem total_eq (c : Kind) (f : S31 → ℝ) :
    (∑ i ∈ Finset.range 11, source c i f) = total c f := by
  cases c
  · exact all_bins (leftSide.map Sum.inl) f
  · exact all_bins residual f
  · exact (all_low (rightSide.map Sum.inl) f).trans (value_credit f .right (by decide +kernel))
  · exact (all_low residual f).trans (value_credit f .rest (by decide +kernel))

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge.ScoreRoll
