import HeapBounds.RollFee

/-! The final low is the resolved low plus the mean of two high
continuations and a local adjustment. The adjustment vanishes unless
the child leaves a pending state. -/
namespace HeapBounds.Truncation.Concrete.Count.Roll
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option Elab.async false


def after (k : ℕ) (x : S31) := Serial.endPay k (.inl x)

def changeAt (k : ℕ) (z : S31 ⊕ P31) :=
  Serial.endPay k z - (thirtyOne.resolve z).price (after k)

def correction (k : ℕ) (x : S31) :=
  (thirtyOne.low true x).out.eval (changeAt k)

theorem terminal_eq (k : ℕ) (x : S31) :
    Serial.terminal k x = Serial.fee x + Serial.gap k +
      ((Serial.P x).eval (Serial.read 0) + (Serial.P x).eval (Serial.read k))/2 +
      correction k x := by
  have a : Serial.terminal k x = (Serial.step x).price (after k) + correction k x := by
    rw [Serial.terminal,Serial.step,Step.bind_price,correction]
    unfold changeAt Step.price
    rw [Dist.sub]
    ring
  have E : after k = (fun x => Serial.gap k + (Serial.read 0 x + Serial.read k x)/2) := rfl
  rw [a,E]
  unfold Step.price Serial.fee Serial.P
  simp only [div_eq_mul_inv,Dist.add,Dist.const,Dist.scale_right]
  ring

theorem ordinary_zero (k : ℕ) (x : S31) :
    (thirtyOne.low true x).out.eval (changeAt k) =
      (thirtyOne.low true x).out.eval
        (fun z => match z with | .inl _ => 0 | .inr p => changeAt k (.inr p)) := by
  apply congrArg (thirtyOne.low true x).out.eval
  funext z
  cases z with
  | inr _ => rfl
  | inl x =>
    change after k x - (0 + after k x) = 0
    ring

theorem correction_dir (k : ℕ) (x y : X) : correction k (d x y) = 0 := by
  rw [correction,ordinary_zero]
  exact (fill31 (.d x y)).const 0

theorem correction_both (k : ℕ) (x y : X) : correction k (u x y) = 0 := by
  rw [correction,ordinary_zero]
  change Prob.half.combine ((fill31 (.d x y)).eval fun _ => 0)
    ((fill31 (.d y x)).eval fun _ => 0) = 0
  rw [Dist.const,Dist.const]
  unfold Prob.combine
  ring

theorem wait_eq (k : ℕ) (x y : X) :
    Serial.wait k (x,y) = Serial.wait k (x,base) + H 0 y := by
  induction k generalizing x with
  | zero =>
    change vacancy x + direct31 (Serial.read 0) 0 x y =
      vacancy x + direct31 (Serial.read 0) 0 x base + H 0 y
    rw [read_seed,read_seed,base_zero]
    unfold inc
    ring
  | succ k ih =>
    let h := fifteen.high true x
    change h.fee + (1:ℕ) + h.out.eval (fun z => Serial.wait k (z,y)) =
      h.fee + (1:ℕ) + h.out.eval (fun z => Serial.wait k (z,base)) + H 0 y
    rw [funext ih,Dist.add,Dist.const]
    ring

def adjust (k : ℕ) (x : X) :=
  k - Serial.gap k + Serial.wait k (x,base) - vacancy x - (Gk 0 x + Gk k x)/2

theorem change_pair (k : ℕ) (x y : X) :
    changeAt k (.inr (x,y)) = adjust k x - 15/62*normal x*inc k y := by
  let a := fill31 (.d x y)
  change k + Serial.wait k (x,y) -
    (vacancy x + a.eval fun z => Serial.gap k + (Serial.read 0 z + Serial.read k z)/2) = _
  have e (n : ℕ) : a.eval (Serial.read n) = direct31 (Serial.read n) 0 x y := rfl
  simp only [div_eq_mul_inv,Dist.add,Dist.const,Dist.scale_right,e,read_seed]
  rw [wait_eq]
  unfold adjust inc
  ring

end
end HeapBounds.Truncation.Concrete.Count.Roll

