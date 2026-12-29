import HeapBounds.SerialChild
import HeapBounds.EraseLaw

namespace HeapBounds.Truncation.Concrete.Count.Serial
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! Split the last low into a unary price and a single product.
Only the regular result allows the other child to take a high call. -/

def quote (t : Guard.Word) (x : layer5.S) := run5.quote x t
def D (t : Guard.Word) (x y : S31) := quote (.L :: t) (known x y)

theorem split (t : Guard.Word) (x y : S31) :
    D t x y = (Prob.reciprocal 63).combine
      ((thirtyOne.high true x).price (fun z => quote t (known z y)) + 1)
      ((thirtyOne.low true x).price (fun z => quote t (thirtyOne.returned y z))) := by
  rw [D,quote,Machine.price]
  change (unsealed.knownL true (.d x y)).price (quote t) = _
  erw [Level.knownL,Step.mix_price]
  let h := thirtyOne.high true x
  change (Prob.reciprocal 63).combine
    (h.fee + (1:ℕ) + h.out.eval (fun z => quote t (known z y))) _ = _
  simp only [h,Step.price,Nat.cast_one,add_right_comm _ (1:ℝ)]
  rfl

theorem wait_value (k : ℕ) (p : P31) (y : S31) :
    High.price k (owed p y) = k + wait k p + read 0 y := by
  induction k generalizing p with
  | zero =>
    rw [High.price0,wait,Nat.cast_zero,zero_add]
    rfl
  | succ k ih =>
    rw [High.price_step,wait]
    let h := thirtyOne.pendingH true p
    change h.fee + (1:ℕ) + h.out.eval (fun z => High.price k (owed z y)) = _
    rw [funext ih,Dist.add,Dist.add,Dist.const,Dist.const]
    unfold h Step.price
    push_cast
    ring

theorem returned (k : ℕ) (y : S31) (z : S31 ⊕ P31) :
    quote (High.word k) (thirtyOne.returned y z) =
      endPay k z + read 0 y + ((read k y - read 0 y)/2)*High.normal z := by
  cases z with
  | inr p =>
    change High.price k (owed p y) = _
    rw [wait_value]
    simp [endPay,High.normal]
  | inl z =>
    change High.price k (High.both z y) = _
    cases k with
    | zero =>
      rw [High.price0]
      change read 0 z + read 0 y = _
      simp only [endPay,gap,ite_true]
      ring
    | succ n =>
      rw [High.price_both]
      simp only [endPay,High.normal,gap,Nat.succ_ne_zero,ite_false,read,High.up]
      push_cast
      ring

theorem base (k : ℕ) (x y : S31) :
    D (High.word k) x y =
      (1+k+read (k+1) x+62*terminal k x+
        31*(regular x * (read k y - read 0 y)))/63 + read 0 y := by
  have h (z : S31) : quote (High.word k) (known z y) = k + read k z + read 0 y :=
    High.price_dir k z y
  rw [split,funext h,funext (returned k y)]
  simp only [Step.price,Dist.add,Dist.const,Dist.mul,terminal,regular,High.regular,
      Prob.combine,Prob.reciprocal]
  have e : read (k+1) x = (thirtyOne.high true x).price (read k) := by rw [read,High.up]
  rw [e,Step.price]
  push_cast
  ring

def inc (x : S31) := read 2 x - read 1 x

theorem charged (x : layer5.S) (t : Guard.Word) :
    (unsealed.high true x).price (quote (.L :: t)) =
      quote (.L :: t) x + (High.price 2 x - High.price 1 x) := by
  have e := Erase.priceL t x
  have h := Erase.priceH [] x
  rw [Machine.price] at e
  change High.price 2 x = High.price 1 x + _ at h
  rw [h,add_sub_cancel_left]
  cases x <;> exact e

theorem before (t : Guard.Word) (x y : S31) :
    (thirtyOne.high true x).price (fun z => D t z y) = D t x y + inc x := by
  have e := charged (known x y) t
  change (thirtyOne.high true x).fee + (1:ℕ) +
    (thirtyOne.high true x).out.eval (fun z => D t z y) =
      D t x y + (High.price 2 (High.dir x y) - High.price 1 (High.dir x y)) at e
  rw [High.price_dir,High.price_dir] at e
  push_cast at e
  unfold Step.price inc read
  linarith only [e]

end
end HeapBounds.Truncation.Concrete.Count.Serial
