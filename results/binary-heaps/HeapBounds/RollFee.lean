import HeapBounds.RollRead

/-! The untreated side enters the low fee with the same coefficient for
both possible returns. A vacancy omits precisely one root-slot charge. -/
namespace HeapBounds.Truncation.Concrete.Count.Roll
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option Elab.async false


def vacancy (x : X) := (thirtyOne.clear true (x,base)).fee
def movement (x : X) := (fifteen.orderedL true x base).fee

theorem vacancy_eq (x : X) : movement x = vacancy x + 1/31 := by
  let h := (fifteen.high true x).fee
  let l := (fifteen.low true x).fee
  change (Prob.reciprocal 31).combine (h+(1:ℕ)) l =
    (Prob.reciprocal 31).combine h l + 1/31
  norm_num [Prob.combine,Prob.reciprocal]
  ring

theorem fee_dir (x y : X) : Serial.fee (d x y) = movement x := by
  change movement x + (fill31 (.d x y)).eval (fun _ => 0) = movement x
  rw [Dist.const,add_zero]

theorem fee_both (x y : X) :
    Serial.fee (u x y) = (vacancy x + vacancy y)/2 + 1/31 + 1 := by
  change Prob.half.combine (movement x) (movement y) + (1:ℕ) +
    Prob.half.combine ((fill31 (.d x y)).eval (fun _ => 0))
      ((fill31 (.d y x)).eval (fun _ => 0)) = _
  rw [vacancy_eq,vacancy_eq,Dist.const,Dist.const]
  norm_num [Prob.combine,Prob.half,Prob.reciprocal]
  ring

def opening (p : G) := (fifteen.clear true p).out
def due (p : G) := (thirtyOne.low true (q p base)).fee

theorem fee_debt (p : G) (y : X) :
    Serial.fee (q p y) = due p + ((opening p).eval vacancy + vacancy y)/2 := by
  change due p + Prob.half.combine ((opening p).eval vacancy)
    ((opening p).eval fun _ => vacancy y) = _
  rw [Dist.const]
  norm_num [Prob.combine,Prob.half,Prob.reciprocal]
  ring

theorem fee_back (y : X) (z : X ⊕ G) :
    Serial.fee (fifteen.returned y z) =
      Serial.fee (fifteen.returned base z) + (vacancy y-vacancy base)/2 := by
  cases z with
  | inl x =>
    change Serial.fee (u x y) = Serial.fee (u x base) + _
    rw [fee_both,fee_both]
    ring
  | inr p =>
    change Serial.fee (q p y) = Serial.fee (q p base) + _
    rw [fee_debt,fee_debt]
    ring

def price (x : X) := direct31 Serial.fee 0 x base

theorem fee_seed (x y : X) :
    direct31 Serial.fee 0 x y = price x + 15/31*(vacancy y-vacancy base) := by
  let a := (fifteen.high true x).out
  let b := (fifteen.low true x).out
  let upper (v : X) := a.eval fun r => Serial.fee (d r v)
  let lower (v : X) := b.eval fun z => Serial.fee (fifteen.returned v z)
  have e : lower y = lower base + (vacancy y-vacancy base)/2 := by
    unfold lower
    rw [funext (fee_back y),Dist.add,Dist.const]
  have e' : upper y = upper base := by simp only [upper,fee_dir]
  change (Prob.reciprocal 31).combine (upper y) (lower y) =
    (Prob.reciprocal 31).combine (upper base) (lower base) + 15/31*(vacancy y-vacancy base)
  rw [e,e']
  unfold Prob.combine Prob.reciprocal
  push_cast
  ring

end
end HeapBounds.Truncation.Concrete.Count.Roll

