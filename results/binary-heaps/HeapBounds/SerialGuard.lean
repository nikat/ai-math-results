import HeapBounds.SerialBack

namespace HeapBounds.Truncation.Concrete.Count.Serial
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! Guard evolution with further low calls. In the 30:31 mixture the
open low on the first side can be written in terms of one full low
and the price in the ordinary direction. -/

def E (t : Guard.Word) (b : Bool) (x y : K31) :=
  quote (.L :: t) (sideE b x (.inl y))

def G (t : Guard.Word) (x y : K31) := (30*E t false x y + 31*E t true y x)/61

def J (t : Guard.Word) (b : Bool) (x y : K31) :=
  (thirtyOne.j true (.e b x (.inl y))).price (fun z => quote (.L :: t) (.inl z))

theorem j_eq (t : Guard.Word) (b : Bool) (x y : K31) :
    J t b x y = E t b x y + inc (.inl x) + Level.bit b := by
  have h := charged (sideE b x (.inl y)) t
  change (thirtyOne.j true (.e b x (.inl y))).fee + (1:ℕ) +
    (thirtyOne.j true (.e b x (.inl y))).out.eval (fun z => quote (.L :: t) (.inl z)) =
      E t b x y + (High.price 2 (High.guard b x (.inl y)) -
        High.price 1 (High.guard b x (.inl y))) at h
  rw [High.price_guard,High.price_guard] at h
  push_cast at h
  unfold J Step.price inc read
  linarith only [h]

theorem guard_split (t : Guard.Word) (b : Bool) (x y : K31) :
    E (.L :: t) b x y = (Prob.reciprocal 63).combine
      (J t b x y + 1) ((unsealed.K true (.e b x (.inl y))).price (quote (.L :: t))) := by
  rw [E,quote,Machine.price]
  change (unsealed.knownL true (.e b x (.inl y))).price (quote (.L :: t)) = _
  erw [Level.knownL,Step.mix_price]
  unfold J
  simp only [Step.price,Level.knownH,Step.tests,Step.pay,Step.map,Nat.cast_one,
    add_right_comm _ (1:ℝ)]
  rfl

theorem tagged (x : K31) (f : S31 → ℝ) :
    (thirtyOne.knownL true x).price f = fee (.inl x) + (P (.inl x)).eval f := by
  change _ = (step (.inl x)).price f
  rw [step,Step.bind_price]
  change _ = (thirtyOne.knownL true x).price (fun z => 0 + f z)
  simp

theorem open_eq (x : K31) (f : S31 → ℝ) :
    (thirtyOne.K true x).price f =
      (31*(fee (.inl x) + (P (.inl x)).eval f) -
        (thirtyOne.high true (.inl x)).price f)/30 := by
  rw [← tagged,thirtyOne.open_kernel (by decide)]
  change _ = (31*(thirtyOne.knownL true x).price f - (thirtyOne.knownH true x).price f)/30
  norm_num

theorem lower (t : Guard.Word) (x y : K31) :
    E (.L :: t) false x y =
      (1 + 2*(E t false x y + inc (.inl x)) +
       61*((31*(fee (.inl x)+(P (.inl x)).eval (fun z => D t z (.inl y))) -
        (D t (.inl x) (.inl y) + inc (.inl x)))/30))/63 := by
  rw [guard_split]
  change (Prob.reciprocal 63).combine _
    ((Step.mix (Prob.reciprocal 62)
      ((thirtyOne.j true (.e false x (.inl y))).map Sum.inl)
      (((thirtyOne.K true x).map (thirtyOne.guardOut false (.inl y))).lift (by decide))).price
        (quote (.L :: t))) = _
  erw [Step.mix_price]
  change (Prob.reciprocal 63).combine _ ((Prob.reciprocal 62).combine (J t false x y)
    ((thirtyOne.K true x).price (fun z => D t z (.inl y)))) = _
  rw [j_eq,open_eq,before]
  simp only [Prob.combine,Prob.reciprocal,Level.bit,Bool.false_eq_true,ite_false]
  push_cast
  ring

theorem upper (t : Guard.Word) (x y : K31) :
    E (.L :: t) true y x =
      (3 + 2*(E t true y x + inc (.inl y)) +
       61*(fee (.inl y)+(P (.inl y)).eval (D t (.inl x))))/63 := by
  rw [guard_split]
  let middle : Step thirtyOne.Next 10 :=
    (((thirtyOne.J true y).map (fun z => thirtyOne.dir (.inl x) (.inl z))).tests 1).lift
      (w:=10) (by decide)
  let lower : Step thirtyOne.Next 10 :=
    ((thirtyOne.K true y).map (thirtyOne.guardOut true (.inl x))).lift (by decide)
  let top : Step thirtyOne.Next 10 := (thirtyOne.j true (.e true y (.inl x))).map Sum.inl
  change (Prob.reciprocal 63).combine _
    ((Step.mix (Prob.reciprocal 62) top
      (Step.mix (Prob.reciprocal 31) middle lower)).price (quote (.L :: t))) = _
  erw [Step.mix_price]
  change (Prob.reciprocal 63).combine _ ((Prob.reciprocal 62).combine (J t true y x)
    ((thirtyOne.knownL true y).price (D t (.inl x)))) = _
  rw [j_eq,tagged]
  simp only [Prob.combine,Prob.reciprocal,Level.bit,ite_true]
  push_cast
  ring

theorem guard_step (t : Guard.Word) (x y : K31) :
    G (.L :: t) x y =
      (2*G t x y + (123+60*inc (.inl x)+62*inc (.inl y))/61 +
       31*(fee (.inl x)+(P (.inl x)).eval (fun z => D t z (.inl y))) -
       (D t (.inl x) (.inl y)+inc (.inl x)) +
       31*(fee (.inl y)+(P (.inl y)).eval (D t (.inl x))))/63 := by
  rw [G,lower,upper,G]
  ring

end
end HeapBounds.Truncation.Concrete.Count.Serial
