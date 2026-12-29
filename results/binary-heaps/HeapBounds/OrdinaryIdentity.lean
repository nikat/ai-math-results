import HeapBounds.SerialAlt
import HeapBounds.Paid63

/-! Recover the ordinary word price by charging the first vacancy
against the observed cost of the join. The guard and the two direct
orientations then use the same low-visit recurrence. -/
namespace HeapBounds.Truncation.Concrete.Count.Serial.Plain
open Boundary
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000
set_option Elab.async false

def pair := leftSide.prod rightSide
def marked : Law := init pair
def basic : Law := residual.prod residual

def offset : ℝ := 523679781887/116601423750

theorem fee_eq : Join.stage.fee - 1 + 1/63 - 2/315 = offset := by
  have e := Paid63.formation_fee
  change Join.stage.fee + 2*(304/9+Paid.formation.fee) = b63 at e
  have f := Paid.joint_price (fun _ => 0)
  simp only [Step.price,Dist.const,add_zero] at f
  rw [f] at e
  unfold b63 at e
  unfold offset
  linarith

theorem guard_vacancy (b : Bool) (x y : K31) (w : Guard.Word) :
    (unsealed.vacant true (.e b x (.inl y))).price (quote w) =
      E w b x y - 1/63 := by
  erw [Level.vacancy,E,quote,Machine.price]
  push_cast
  rfl

theorem sampled {S T : Type} {u : ℕ} (d : Dist S) (g : S → Step T u) (f : T → ℝ) :
    (Step.sample d g).price f = d.eval (fun x => (g x).price f) := by
  simp only [Step.price,Dist.add]
  rfl

theorem guard_price (x y : K31) (w : Guard.Word) :
    (thirtyOne.form (Dist.point (x,y)) true).price (quote w) = G w x y - 1/63 := by
  let d := thirtyOne.selected (Dist.point (x,y)) true
  change (Step.sample d (unsealed.vacant true)).price (quote w) = _
  erw [sampled]
  change (Prob.ratio 30 61 (by decide)).combine
    ((unsealed.vacant true (.e false x (.inl y))).price (quote w))
    ((unsealed.vacant true (.e true y (.inl x))).price (quote w)) = _
  erw [guard_vacancy,guard_vacancy,G]
  simp only [Prob.combine,Prob.ratio]
  push_cast
  ring

theorem marked_price (w : Guard.Word) (t : thirtyOne.Pair) :
    (Join.applyJoin (.inl t)).price (quote w) =
      (G w t.1 t.2 + 1 + D w (.inl t.2) (.inl t.1))/2 - 1/63 := by
  erw [Join.applyJoin,Join.matched,Step.mix_price,Step.tests_price,Step.lift_price]
  erw [guard_price]
  change Prob.half.combine _ (back w (.inl t.2) (.inl t.1)) = _
  rw [back_eq,fair_eq]
  push_cast
  ring

theorem ordinary_price (w : Guard.Word) (t : S31 × S31) :
    (Join.applyJoin (.inr t)).price (quote w) = D w t.1 t.2 - 1/63 :=
  back_eq w t.1 t.2

def guardedAverage (w : Guard.Word) := pair.eval fun t => G w t.1 t.2

theorem identity (w : Guard.Word) :
    plainCost law63 w + offset =
      (2*guardedAverage w + 2*(switch marked).eval (fun t => D w t.1 t.2) +
       311*basic.eval (fun t => D w t.1 t.2))/315 := by
  have h : Join.stage.price (quote w) =
      Join.inputs.eval (fun t => (Join.applyJoin t).price (quote w)) + 1 := by
    erw [Join.stage,Step.tests_price,sampled]
    push_cast
    ring
  change Join.stage.fee + plainCost law63 w = (Prob.ratio 4 315 (by decide)).combine
    (pair.eval (fun t => (Join.applyJoin (.inl t)).price (quote w)))
    (basic.eval (fun t => (Join.applyJoin (.inr t)).price (quote w))) + 1 at h
  simp only [marked_price,ordinary_price,div_eq_inv_mul,Dist.add,Dist.sub,Dist.mul,
    Dist.const,Prob.combine,Prob.ratio] at h
  push_cast at h
  change _ = (2*guardedAverage w + 2*pair.eval (fun t => D w (.inl t.2) (.inl t.1)) +
       311*basic.eval (fun t => D w t.1 t.2))/315
  unfold guardedAverage
  linarith only [h,fee_eq]

end
end HeapBounds.Truncation.Concrete.Count.Serial.Plain

#print axioms HeapBounds.Truncation.Concrete.Count.Serial.Plain.identity
