import HeapBounds.JoinConditional

/-!
# The actual guard comparison at size 63

The open side costs J on a high call and K on a low call after
removing the highest slot. The two preserving slots have charge
J+1 in branch A and J+2 in branch B. Branch B also has the middle
case where the untouched child is promoted to the first position.
-/
namespace HeapBounds.Truncation.Concrete.Boundary.Join
open Inventory.Lower.ThirtyOne
open Marginal (di un s0 s1 s2 s3 s4)
open Series (d15 u15 d31 u31 node)
open Paid (H L)
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

def top (x : thirtyOne.Known) := (thirtyOne.J true x).fee
def bottom (x : thirtyOne.Known) := (thirtyOne.K true x).fee
def feeA (x : thirtyOne.Known) :=
  (unsealed.vacant true (.e false x (.inl default31))).fee
def feeB (x : thirtyOne.Known) :=
  (unsealed.vacant true (.e true x (.inl default31))).fee

theorem chargeA (x : thirtyOne.Known) :
    feeA x = (2/63)*(top x+1)+(61/63)*bottom x := by
  change (Prob.reciprocal 63).combine (top x+(1:ℕ))
    ((Prob.reciprocal 62).combine (top x+(1:ℕ)) (bottom x)) = _
  simp only [Prob.combine,Prob.reciprocal]
  push_cast
  ring

theorem chargeB (x : thirtyOne.Known) :
    feeB x = (61*lo (.inl x)+2*hi (.inl x)+2)/63 := by
  let h := top x
  let l := bottom x
  change (Prob.reciprocal 63).combine (h+(2:ℕ))
    ((Prob.reciprocal 62).combine (h+(2:ℕ)) ((Prob.reciprocal 31).combine (h+(1:ℕ)) l)) =
      (61*(Prob.reciprocal 31).combine (h+(1:ℕ)) l+2*(h+(1:ℕ))+2)/63
  simp only [Prob.combine,Prob.reciprocal]
  push_cast
  ring

theorem left_open (y : fifteen.S) :
    top (.d (code 12) y) = leftHigh ∧ bottom (.d (code 12) y) = leftLow := by
  let h := H true (sevenOf 2)
  let l := L true (sevenOf 2)
  let p := (Prob.reciprocal 15).combine (h+(1:ℕ)) l
  change Prob.half.combine (h+(2:ℕ)) (h+(2:ℕ)) = leftHigh ∧
    Prob.half.combine p p+(1:ℕ) = leftLow
  rw [Paid.eqAvg,Paid.eqAvg]
  simp only [p,h,l,(Paid.visit7 _ _).1,(Paid.visit7 _ _).2]
  norm_num [leftHigh,leftLow,known,expose,Prob.combine,Prob.reciprocal]
  constructor <;> ring

theorem left_guard : leftSide.eval feeA = fillA := by
  apply Marginal.left_const
  intro x hx
  obtain ⟨y,rfl⟩ := Marginal.left_shape x hx
  erw [chargeA,(left_open y).1,(left_open y).2,fillA]
  ring

theorem right_guard :
    rightMass * rightSide.eval feeB = fillB rightMass aMass bMass := by
  rw [funext chargeB,fillB_eq,← right_high,← right_low]
  simp only [div_eq_inv_mul,Dist.mul,Dist.add,Dist.const]
  ring

/-- The marked branch pays one extra comparison before choosing
between the two guard orientations. The opposite root win is
an ordinary vacant call. -/
def matched (p : thirtyOne.Pair) : Step layer5.S 12 :=
  Step.mix Prob.half
    ((thirtyOne.form (Dist.point p) true).tests 1)
    ((unsealed.vacant true (.d (.inl p.2) (.inl p.1))).lift (by decide))

theorem matched_out (p : thirtyOne.Pair) : (matched p).out = selected p := rfl

theorem form_charge (l r : thirtyOne.Known) :
    (thirtyOne.form (Dist.point (l,r)) true).fee =
      (30/61)*feeA l+(31/61)*feeB r := by
  change (Prob.ratio 30 61 (by decide)).combine (feeA l) (feeB r) = _
  simp only [Prob.combine,Prob.ratio]
  push_cast
  ring

theorem matched_charge (l r : thirtyOne.Known) :
    (matched (l,r)).fee =
      (1/2)*(1+(30/61)*feeA l+(31/61)*feeB r)+(1/2)*quote (.inl r) := by
  change Prob.half.combine ((thirtyOne.form (Dist.point (l,r)) true).fee+(1:ℕ))
    (unsealed.vacant true (.d (.inl r) (.inl l))).fee = _
  rw [form_charge,direct_fee]
  simp only [Prob.combine,Prob.reciprocal,Prob.half]
  push_cast
  ring

theorem matched_mean :
    (leftSide.prod rightSide).eval (fun p => (matched p).fee) =
    (1/2)*(1+(30/61)*fillA+(31/61)*rightSide.eval feeB) +
    (1/2)*rightSide.eval (fun r => quote (.inl r)) := by
  change leftSide.eval (fun l => rightSide.eval (fun r => (matched (l,r)).fee)) = _
  simp only [matched_charge,Dist.mul,Dist.add,Dist.const,left_guard]

end
end HeapBounds.Truncation.Concrete.Boundary.Join

