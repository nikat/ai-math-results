import HeapBounds.SortingInvariant
import HeapBounds.SortingBirth

/-! Pushing forward by the storage representative commutes with both
class cuts. Invariant prices therefore retain the same limiting law
even when the raw ordered output does not. -/
namespace HeapBounds.Inventory.Lower.Sorting
open Filter Topology Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false

open Truncation Truncation.Concrete Boundary

local instance : Fintype State := alphabet
set_option linter.concreteInstances false

namespace Parents

def labels := law31.map normal

private theorem prob (a : State → Bool) (ha : ∀ x, a x = a (normal x)) :
    labels.probability a = law31.probability a := by
  change law31.eval (fun x => Dist.indicator a (normal x)) = _
  exact congrArg law31.eval (funext fun x => by simp only [Dist.indicator,← ha x])

private theorem cond (a : State → Bool) (ha : ∀ x, a x = a (normal x))
    (hp : 0 < law31.probability a) (f : State → ℝ) :
    (labels.given a).eval f = (law31.given a).eval (fun x => f (normal x)) := by
  have q : 0 < labels.probability a := by rw [prob a ha]; exact hp
  apply mul_right_cancel₀ hp.ne'
  rw [Dist.given_eval _ _ hp,← prob a ha,Dist.given_eval _ _ q]
  change law31.eval (fun x => Dist.indicator a (normal x) * f (normal x)) = _
  apply congrArg law31.eval
  funext x
  simp only [Dist.indicator,← ha x]

theorem left_prob : labels.probability left31 = 64/9765 :=
  (prob _ (fun x => HeldVisit.Storage.left_test (normalized x))).trans left_probability
theorem right_prob : labels.probability right31 = 2/315 :=
  (prob _ (fun x => HeldVisit.Storage.right_test (normalized x))).trans right_probability

theorem left_eq (f : State → ℝ) :
    (labels.given left31).eval f = leftSide.eval (fun x => f (normal (.inl x))) := by
  have hp : 0 < law31.probability left31 := by rw [left_probability]; norm_num
  exact (cond _ (fun x => HeldVisit.Storage.left_test (normalized x)) hp f).trans
    (Dist.restore _ _ hp (asKnown thirtyOne default31) Sum.inl known_left
      (fun x => f (normal x))).symm

theorem right_eq (f : State → ℝ) :
    (labels.given right31).eval f = rightSide.eval (fun x => f (normal (.inl x))) := by
  have hp : 0 < law31.probability right31 := by rw [right_probability]; norm_num
  exact (cond _ (fun x => HeldVisit.Storage.right_test (normalized x)) hp f).trans
    (Dist.restore _ _ hp (asKnown thirtyOne default31) Sum.inl known_right
      (fun x => f (normal x))).symm

variable [LinearOrder State] {p : Parents}

def Classified (p : Parents) := Law p.population labels 1

theorem Classified.left (h : p.Classified) :
    Law p.cuts.first (labels.given left31) (2/315) := by
  have e := p.cuts.first_law (d:=labels) h
    (show 0 < labels.probability right31 by rw [right_prob]; norm_num)
    (show labels.probability right31 ≤ labels.probability left31 by
      rw [right_prob,left_prob]; norm_num)
  rw [show labels.probability p.cuts.right = 2/315 from right_prob] at e
  exact e

theorem Classified.right (h : p.Classified) :
    Law p.cuts.second (labels.given right31) (2/315) := by
  have e := p.cuts.second_law (d:=labels) h
    (show 0 < labels.probability right31 by rw [right_prob]; norm_num)
    (show labels.probability right31 ≤ labels.probability left31 by
      rw [right_prob,left_prob]; norm_num)
  rw [show labels.probability p.cuts.right = 2/315 from right_prob] at e
  exact e

theorem Classified.rest (h : p.Classified) : Law p.cuts.rest (residual.map normal) (311/315) := by
  apply p.cuts.rest_law (d:=labels) h
    (show 0 < labels.probability right31 by rw [right_prob]; norm_num)
    (show labels.probability right31 ≤ labels.probability left31 by
      rw [right_prob,left_prob]; norm_num)
  intro f
  change labels.eval f = labels.probability right31 *
    ((labels.given left31).eval f + (labels.given right31).eval f) + _
  rw [right_prob,left_eq,right_eq]
  exact conserve (fun x => f (normal x))

theorem Classified.principal (h : p.Classified) {f : Join.Input → ℝ} (hf : Stable f) :
    Forecast (p.principal f) (Join.inputs.eval f) := by
  have a := h.left.product h.right (by norm_num)
    (by rw [p.cuts.first_total]; exact p.cuts.pairs_bound)
    false (fun x y => f (asPair x y))
  have b := h.rest.product h.rest (by norm_num)
    p.cuts.rest_bound true (fun x y => f (.inr (x,y)))
  have e := (a.scale 2).add b
  have l : (labels.given left31).eval (fun x => (labels.given right31).eval fun y =>
      f (asPair x y)) =
      leftSide.eval (fun x => rightSide.eval fun y => f (.inl (x,y))) := by
    simp only [left_eq,right_eq,hf.1]
    rfl
  have r : (residual.map normal).eval (fun x => (residual.map normal).eval fun y =>
      f (.inr (x,y))) =
      residual.eval (fun x => residual.eval fun y => f (.inr (x,y))) := by
    simp only [Dist.map,hf.2]
  rw [l,r] at e
  convert e using 1
  · rfl
  · change (Prob.ratio 4 315 (by decide)).combine
      (leftSide.eval fun x => rightSide.eval fun y => f (.inl (x,y)))
      (residual.eval fun x => residual.eval fun y => f (.inr (x,y))) = _
    simp only [Prob.ratio,Prob.combine]
    push_cast
    ring

end Parents

end
end HeapBounds.Inventory.Lower.Sorting

#print axioms HeapBounds.Inventory.Lower.Sorting.Parents.Classified.principal
