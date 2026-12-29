import HeapBounds.JoinStage

/-!
# The paid formation at the 63-key boundary

The transition remembers which pair was used and its resulting state.
Both 31-key formations are charged at their inventory mean. The pair
identity proves the same accounting with an arbitrary additive price
on each child. Forgetting the pair yields the base law of the word
calculation, with all formation comparisons included.
-/
namespace HeapBounds.Truncation.Concrete.Boundary.Paid63
open Inventory.Lower.ThirtyOne (build_exact exact63)
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

def childCharge := 2*((304:ℝ)/9+Paid.formation.fee)

theorem child_cap : childCharge ∈ Set.Icc (0:ℝ) (102:ℕ) := by
  have h := Paid.formation.cap
  norm_num [Set.mem_Icc] at h
  unfold childCharge
  push_cast
  constructor <;> linarith

def receipt : Step (Join.Input × layer5.S) 115 :=
  ((Step.sample Join.inputs fun p => (Join.applyJoin p).map (Prod.mk p)).tests 1).pay
    (u := 102) childCharge child_cap

def formation : Step layer5.S 115 := receipt.map Prod.snd

theorem same_output : formation.out = law63 := rfl

/-- The same observable may depend on the full state of either
child. No product assumption about the matched pair is needed. -/
theorem pair_price (g : thirtyOne.S → ℝ) (f : layer5.S → ℝ) :
    receipt.price (fun t => Join.childSum g t.1 + f t.2) =
      2*(304/9 + Paid.formation.price g) + Join.stage.price f := by
  change Join.stage.fee + childCharge +
    Join.inputs.eval (fun p => (Join.applyJoin p).out.eval
      fun z => Join.childSum g p + f z) = _
  simp only [Dist.add,Dist.const,Join.inputs_conserve,childCharge,Step.price,Paid.same_output]
  change _ + (2*law31.eval g + Join.stage.out.eval f) = _
  ring

theorem receipt_price (g : thirtyOne.S → ℝ) (f : layer5.S → ℝ) :
    receipt.price (fun t => Join.childSum g t.1 + f t.2) =
      b63 + 2*law31.eval g + law63.eval f := by
  rw [pair_price,Paid.joint_price,Join.stage_price,← exact63,
    Inventory.Lower.ThirtyOne.formation,build_exact]
  ring

theorem joint_price (f : layer5.S → ℝ) :
    formation.price f = b63 + law63.eval f := by
  have e := receipt_price (fun _ => 0) f
  simp only [Join.childSum,Dist.const,zero_add,mul_zero,add_zero] at e
  exact e

theorem formation_fee : formation.fee = b63 := by
  have e := joint_price (fun _ => 0)
  simpa only [Step.price,Dist.const,add_zero] using e

theorem word_price (w : Routing.Word) :
    formation.price (fun x => run5.quote x (letters w)) = b63 + kernels.ordinary.total w := by
  rw [joint_price]
  exact congrArg (b63 + ·) (run5.fromLaw_total (k := 5) (F := 51)
    (by decide) (by norm_num) law63 w).symm

end
end HeapBounds.Truncation.Concrete.Boundary.Paid63

#print axioms HeapBounds.Truncation.Concrete.Boundary.Paid63.same_output
#print axioms HeapBounds.Truncation.Concrete.Boundary.Paid63.receipt_price
#print axioms HeapBounds.Truncation.Concrete.Boundary.Paid63.joint_price
#print axioms HeapBounds.Truncation.Concrete.Boundary.Paid63.formation_fee
#print axioms HeapBounds.Truncation.Concrete.Boundary.Paid63.word_price

