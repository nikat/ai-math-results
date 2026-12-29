import HeapBounds.Class31
import HeapBounds.Right31
import HeapBounds.VisitPopulation

/-!
# Conservation of probability at the 31-key selection

The right class is exhausted. The matching leaves two units of the
left class in a residual population of 9641, in units of 1/9765.
The identity holds for every observable of the entire block.
-/
namespace HeapBounds.Truncation.Concrete
noncomputable section
namespace Dist
variable {S : Type}

def remaining (P Q : S → Bool) := fun x => !(P x || Q x)

theorem split_three (d : Dist S) (P Q : S → Bool)
    (h : ∀ x, P x = true → Q x = false) (f : S → ℝ) :
    d.eval f = d.eval (fun x => indicator P x * f x) +
      d.eval (fun x => indicator Q x * f x) +
      d.eval (fun x => indicator (remaining P Q) x * f x) := by
  rw [← d.add,← d.add]
  apply congrArg d.eval
  funext x
  by_cases hp : P x = true
  · simp [indicator,remaining,hp,h x hp]
  · cases hq : Q x <;> simp [indicator,remaining,hp,hq]

theorem complement_prob (d : Dist S) (P Q : S → Bool)
    (h : ∀ x, P x = true → Q x = false) :
    d.probability (remaining P Q) = 1 - d.probability P - d.probability Q := by
  have he := d.split_three P Q h (fun _ => 1)
  simp only [d.const,mul_one] at he
  unfold probability
  linarith

theorem match_three (d : Dist S) (P Q : S → Bool)
    (h : ∀ x, P x = true → Q x = false)
    (hp : d.probability P = 64/9765) (hq : d.probability Q = 2/315)
    (f : S → ℝ) :
    d.eval f =
      (2/315)*((d.given P).eval f + (d.given Q).eval f) +
      (311/315)*(Dist.mix (Prob.ratio 2 9641 (by decide)) (d.given P)
        (d.given (remaining P Q))).eval f := by
  have hr := d.complement_prob P Q h
  rw [hp,hq] at hr
  have hp' : 0 < d.probability P := by rw [hp]; norm_num
  have hq' : 0 < d.probability Q := by rw [hq]; norm_num
  have hr' : 0 < d.probability (remaining P Q) := by rw [hr]; norm_num
  rw [d.split_three P Q h f,← d.given_eval _ hp',← d.given_eval _ hq',
    ← d.given_eval _ hr',hp,hq,hr]
  simp only [mix,Prob.ratio,Prob.combine]
  push_cast
  ring

theorem restore {T : Type} (d : Dist S) (P : S → Bool)
    (h : 0 < d.probability P) (g : S → T) (k : T → S)
    (hk : ∀ x, P x = true → k (g x) = x) (f : S → ℝ) :
    ((d.given P).map g).eval (fun y => f (k y)) = (d.given P).eval f := by
  apply mul_right_cancel₀ h.ne'
  change (d.given P).eval (fun x => f (k (g x))) * _ = _
  rw [given_eval d P h,given_eval d P h]
  apply congrArg d.eval
  funext x
  by_cases hx : P x = true
  · rw [hk x hx]
  · simp [indicator,hx]

end Dist

namespace Boundary

theorem separate31 (x : fifteen.Next) (h : left31 x = true) : right31 x = false := by
  rcases x with (⟨a,b⟩|⟨i,a,b⟩)|w
  · cases a
    · contradiction
    · rfl
  · contradiction
  · contradiction

theorem known_left (x : fifteen.Next) (h : left31 x = true) :
    Sum.inl (asKnown thirtyOne default31 x) = x := by
  cases x
  · rfl
  · contradiction

theorem known_right (x : fifteen.Next) (h : right31 x = true) :
    Sum.inl (asKnown thirtyOne default31 x) = x := by
  cases x
  · rfl
  · contradiction

theorem conserve (f : thirtyOne.S → ℝ) :
    law31.eval f = (2/315)*(leftSide.eval (fun x => f (.inl x)) +
      rightSide.eval (fun x => f (.inl x))) + (311/315)*residual.eval f := by
  have hl : 0 < law31.probability left31 := by rw [left_probability]; norm_num
  have hr : 0 < law31.probability right31 := by rw [right_probability]; norm_num
  have pl := Dist.restore law31 left31 hl (asKnown thirtyOne default31) Sum.inl known_left f
  have pr := Dist.restore law31 right31 hr (asKnown thirtyOne default31) Sum.inl known_right f
  unfold leftSide rightSide
  rw [pl,pr]
  exact law31.match_three left31 right31 separate31 left_probability right_probability f

end Boundary
end
end HeapBounds.Truncation.Concrete

#print axioms HeapBounds.Truncation.Concrete.Boundary.conserve
