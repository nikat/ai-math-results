import HeapBounds.SerialFirst

namespace HeapBounds.Truncation.Concrete.Count.Serial
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! A deferred return before a further low can be settled independently
of the untouched child. The surcharge corrects the omitted comparison. -/

def back (t : Guard.Word) (x y : S31) :=
  (unsealed.vacant true (.d x y)).price (quote t)

def avg (t : Guard.Word) (y x : S31) := 1 + (D t x y + D t y x)/2

theorem back_eq (t : Guard.Word) (x y : S31) :
    back t x y = D t x y - 1/63 := by
  erw [back,Level.vacancy,D,quote,Machine.price]
  push_cast
  rfl

theorem both (t : Guard.Word) (x y : S31) :
    quote (.L :: t) (loose x y) = avg t y x := by
  let v (u w : S31) := unsealed.vacant true (.d u w)
  let a (u w : S31) := (v u w).fee
  let b (u w : S31) := (v u w).out.eval (quote t)
  let e (u _w : S31) := (Prob.reciprocal 63).combine
    ((thirtyOne.high true u).fee+(1:ℕ)) (thirtyOne.low true u).fee
  let z (u w : S31) := (v u w).out.eval fun _ => (0:ℝ)
  rw [quote,Machine.price]
  change Prob.half.combine (e x y) (e y x) + (1:ℕ) +
    Prob.half.combine (z x y) (z y x) + Prob.half.combine (b x y) (b y x) = _
  have h (u w : S31) : e u w = a u w + 1/63 := by
    change (Prob.reciprocal 63).combine ((thirtyOne.high true u).fee+(1:ℕ))
      (thirtyOne.low true u).fee = (Prob.reciprocal 63).combine (thirtyOne.high true u).fee
        (thirtyOne.low true u).fee + 1/63
    simp only [Prob.reciprocal,Prob.combine]
    push_cast
    ring
  have r (u w : S31) : a u w + b u w = D t u w - 1/63 := back_eq t u w
  rw [h x y,h y x]
  simp only [avg,z,Dist.const,Prob.combine,Prob.half,Prob.reciprocal]
  push_cast
  linarith only [r x y,r y x]

theorem pending (t : Guard.Word) (p : P31) (y : S31) :
    quote (.L :: t) (owed p y) =
      (thirtyOne.clear true p).price (avg t y) + (1/62-1/63) := by
  let c := thirtyOne.clear true p
  let a (u v : S31) := (unsealed.vacant true (.d u v)).fee
  let b (u v : S31) := (unsealed.vacant true (.d u v)).out.eval (quote t)
  let f := Prob.half.combine
  rw [quote,Machine.price]
  change f c.fee c.fee + (1+(Prob.reciprocal 62).val) +
    f (c.out.eval fun z => a z y) (c.out.eval fun z => a y z) +
    f (c.out.eval fun z => b z y) (c.out.eval fun z => b y z) =
      c.price (avg t y) + _
  have r (u v : S31) : D t u v = a u v + b u v + 1/63 :=
    (sub_eq_iff_eq_add.mp (back_eq t u v).symm)
  unfold avg
  simp only [r,f,Step.price,Prob.combine,Prob.half,Prob.reciprocal,div_eq_inv_mul,
    Dist.add,Dist.mul,Dist.const]
  push_cast
  ring

theorem returned_again (t : Guard.Word) (y : S31) (z : S31 ⊕ P31) :
    quote (.L :: t) (thirtyOne.returned y z) =
    (thirtyOne.resolve z).price (avg t y) + (1/62-1/63)*(1-High.normal z) := by
  cases z with
  | inl x =>
    change quote (.L :: t) (loose x y) = 0 + avg t y x + (1/62-1/63)*(1-1)
    rw [both]
    ring
  | inr p =>
    change quote (.L :: t) (owed p y) = (thirtyOne.clear true p).price (avg t y) + (1/62-1/63)*(1-0)
    rw [pending]
    ring

theorem pay_again (t : Guard.Word) (x y : S31) :
    (thirtyOne.low true x).price
      (fun z => quote (.L :: t) (thirtyOne.returned y z)) =
      (step x).price (avg t y) + (1/62-1/63)*(1-regular x) := by
  rw [step,Step.bind_price,funext (returned_again t y)]
  simp only [Step.price,Dist.add,Dist.mul,Dist.sub,Dist.const,regular,High.regular]
  ring

theorem further (t : Guard.Word) (x y : S31) :
    D (.L :: t) x y =
      (63 + inc x + D t x y + 62*fee x + (1-regular x)/63 +
      31*((P x).eval (fun z => D t z y) + (P x).eval (D t y)))/63 := by
  rw [split,pay_again]
  change (Prob.reciprocal 63).combine
    ((thirtyOne.high true x).price (fun z => D t z y)+1) _ = _
  rw [before]
  unfold avg
  simp only [Step.price,fee,P,Dist.add,Dist.const,div_eq_inv_mul,Dist.mul,
    Prob.combine,Prob.reciprocal]
  push_cast
  ring

end
end HeapBounds.Truncation.Concrete.Count.Serial
