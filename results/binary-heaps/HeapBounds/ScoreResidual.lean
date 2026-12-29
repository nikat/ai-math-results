import HeapBounds.ScoreHeldU

/-!
# Score polynomials before and after the low residual call

The retained mass is 311/315. We derive the two unnormalized
polynomials from the actual law, with a fractional cut of the
left class and an exhaustive cut of the right class.
-/
namespace HeapBounds.Truncation.Concrete.Boundary.Series
open Inventory.Lower.ThirtyOne
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

variable (q : ℝ)

theorem code_node (c : ℕ) : code c = node (c%25/5) (c%5) (decide (c < 25)) := by
  by_cases h : c < 25 <;> simp [code,node,h,d15,u15] <;> rfl

theorem held_rate (later : Bool) (c : ℕ) :
    (heldOutput c).eval (score q later) = Score.score q later c := by
  let i := c%25/5
  let j := c%5
  let alt := if c = 18 then onU held (code c) true
    else if c < 25 then Dist.mix Prob.half (orientation i j) (orientation j i)
    else orientation i j
  have hT : (14/29)*(onT (code c)).eval (score q later) =
      Score.onT q later i j (decide (c < 25)) := by
    rw [code_node]
    exact onT_rate _ _ _ _ _
  have hU : (15/29)*alt.eval (score q later) =
      if c = 18 then Score.onU q later i j true else if c < 25 then
        (Score.onU q later i j false+Score.onU q later j i false)/2
      else Score.onU q later i j false := by
    unfold alt
    by_cases h : c = 18
    · subst c
      rw [ite_eq_left rfl,ite_eq_left rfl]
      exact skip_eq q later
    · rw [ite_eq_right h,ite_eq_right h]
      split
      · rw [← orient_eq,← orient_eq]
        simp only [Dist.mix,Prob.half,Prob.combine,Prob.reciprocal]
        push_cast
        ring
      · exact orient_eq _ _ _ _
  change (Prob.ratio 14 29 (by decide)).combine ((onT (code c)).eval (score q later))
    (alt.eval (score q later)) = _
  have e := congrArg₂ (· + ·) hT hU
  apply Eq.trans _ e
  simp only [Prob.ratio,Prob.combine]
  push_cast
  ring

theorem plain_rate (later : Bool) (i j : ℕ) :
    Prob.half.combine
      (fill q later (.d (node 2 3 true) (node i j true)))
      (fill q later (.d (node i j true) (node 2 3 true))) =
        Score.pair q later i j := by
  have half (x y : ℝ) : Prob.half.combine x y = (x+y)/2 := by
    simp only [Prob.half,Prob.combine,Prob.reciprocal]
    push_cast
    ring
  rw [half,fill_node q later 2 3 true,fill_node q later i j true]
  simp only [stay,visit,Score.pair]

theorem total_eq (later : Bool) :
    law31.eval (score q later) = Score.total q later := by
  have mixed : (normalPair 13 18).eval (score q later) = Score.pair q later 3 3 :=
    plain_rate q later 3 3
  have same : (normalPair 13 13).eval (score q later) = Score.pair q later 2 3 :=
    plain_rate q later 2 3
  rw [law31_eval,funext (held_rate q later),mixed,same,Score.total]

theorem retain {S : Type} (d : Dist S) (p r : S → Bool)
    (hl : d.probability p = 64/9765) (hr : d.probability r = 2/315)
    (hs : ∀ x, p x = true → r x = false) (f : S → ℝ) :
    d.eval (fun x => (if r x then 0 else if p x then 1-rightMass/leftMass else 1)*f x) =
      (311/315)*(Dist.mix (Prob.ratio 2 9641 (by decide))
       (d.given p) (d.given (Dist.remaining p r))).eval f := by
  let u := Dist.remaining p r
  have hu : d.probability u = 9639/9765 := by
    rw [show u = Dist.remaining p r from rfl,Dist.complement_prob d p r hs,hl,hr]
    norm_num
  have hp : 0 < d.probability p := by rw [hl]; norm_num
  have hq : 0 < d.probability u := by rw [hu]; norm_num
  have e : (fun x => (if r x then 0 else if p x then 1-rightMass/leftMass else 1)*f x) =
      (fun x => (1-rightMass/leftMass)*(Dist.indicator p x*f x)+
        Dist.indicator u x*f x) := by
    funext x
    by_cases h : p x = true
    · simp [Dist.indicator,u,Dist.remaining,h,hs _ h]
    · cases h' : r x <;> simp [Dist.indicator,u,Dist.remaining,h,h']
  rw [e,d.add,d.mul,← Dist.given_eval d p hp,← Dist.given_eval d u hq,hl,hu,right_exact,left_exact]
  simp only [u,Dist.mix,Prob.combine,Prob.ratio]
  push_cast
  ring

theorem weight_eq (f : thirtyOne.S → ℝ) :
    law31.eval (fun x => weight x*f x) = (311/315)*residual.eval f :=
  retain law31 left31 right31 left_probability right_probability separate31 f

theorem before : (311/315)*residual.eval (s31 q) = Score.before q := by
  have e : (fun x => weight x*s31 q x) = score q false := by
    funext x
    cases x
    · change _ * 0 = (0:ℝ)
      rw [mul_zero]
    · change 1 * _ = _
      rw [one_mul]
      rfl
  rw [← weight_eq,e,total_eq,Score.before_exact]

theorem after : (311/315)*residual.eval (v31 q) = Score.after q := by
  rw [← weight_eq]
  exact (total_eq q true).trans (Score.after_exact q)

end
end HeapBounds.Truncation.Concrete.Boundary.Series

#print axioms HeapBounds.Truncation.Concrete.Boundary.Series.before
#print axioms HeapBounds.Truncation.Concrete.Boundary.Series.after

