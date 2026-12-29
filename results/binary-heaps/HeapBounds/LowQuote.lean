import HeapBounds.PairLaw
import HeapBounds.CloseBalance

/-!
# Single ordinary low call

For a directed state the unopened child contributes its completion
cost. If the orientation is hidden the two directions are averaged.
The same formula applies to the part of a deferred return which
depends on the unopened child, even after sealing the upper vacancy.
-/
namespace HeapBounds.Truncation.Concrete.Count.Low
open Boundary
open Closing (F)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 1200000
set_option Elab.async false

def price (x : layer5.S) := (run5.run false x).price layer5.finish

theorem quote (x : layer5.S) : run5.quote x [.L] = price x := by
  rw [Machine.price]
  have h : (fun z => run5.quote z []) = layer5.finish := by
    funext z
    exact zero_add _
  rw [h]
  rfl

def V (x : S31) := (unsealed.vacant true (.d x Closing.fixed)).price unsealed.finish
def G (b : Bool) (x : K31) := (unsealed.vacant true (.e b x Closing.fixed)).price unsealed.finish

theorem vacancy (x : thirtyOne.Directed) :
    price (.inl x) = (unsealed.vacant true x).price unsealed.finish+1/63 := by
  change (unsealed.knownL true x).price unsealed.finish = _
  erw [Level.vacancy]
  push_cast
  ring

theorem oriented (x y : S31) :
    (unsealed.vacant true (.d x y)).price unsealed.finish = V x + F y := by
  let h := (unsealed.vacant true (.d x Closing.fixed)).fee
  change h+Closing.D x y = (h+Closing.D x Closing.fixed)+F y
  rw [Closing.d_split x y,add_assoc]

theorem directed (x y : S31) : price (known x y) = V x + F y + 1/63 := by
  rw [known,vacancy,oriented]

theorem guarded (b : Bool) (x : K31) (y : S31) :
    price (sideE b x y) = G b x + F y + 1/63 := by
  rw [sideE,vacancy]
  let h := (unsealed.vacant true (.e b x Closing.fixed)).fee
  have hz : (unsealed.vacant true (.e b x y)).fee = h := by cases b <;> rfl
  change (unsealed.vacant true (.e b x y)).fee+Closing.E b x y+1/63 =
    (h+Closing.E b x Closing.fixed)+F y+1/63
  rw [hz,Closing.e_split b x y]
  simp only [add_assoc]

theorem undecided (x y : S31) : price (loose x y) =
    1 + ((V x+F y)+(V y+F x))/2 + 1/63 := by
  let a (u v : S31) := (unsealed.vacant true (.d u v)).fee
  let b (u v : S31) := Closing.D u v
  let z (u v : S31) := (unsealed.vacant true (.d u v)).out.eval fun _ => (0:ℝ)
  let h (u _v : S31) := (Prob.reciprocal 63).combine
    ((thirtyOne.high true u).fee+(1:ℕ)) (thirtyOne.low true u).fee
  change Prob.half.combine (h x y) (h y x) + (1:ℕ) +
    Prob.half.combine (z x y) (z y x) + Prob.half.combine (b x y) (b y x) = _
  have inc (u v : S31) : h u v = a u v+1/63 := by
    change (Prob.reciprocal 63).combine ((thirtyOne.high true u).fee+(1:ℕ))
      (thirtyOne.low true u).fee = (Prob.reciprocal 63).combine (thirtyOne.high true u).fee
        (thirtyOne.low true u).fee + 1/63
    simp only [Prob.combine,Prob.reciprocal]
    push_cast
    ring
  have e (u v : S31) : V u+F v = a u v+b u v := (oriented u v).symm
  rw [e,e,inc,inc]
  simp only [z,Dist.const,Prob.combine,Prob.half,Prob.reciprocal]
  push_cast
  ring

theorem pending (p : P31) (y : S31) :
    price (owed p y) =
      1+1/62+(thirtyOne.clear true p).price (fun x => ((V x+F y)+(V y+F x))/2) := by
  let c := thirtyOne.clear true p
  let a (u v : S31) := (unsealed.vacant true (.d u v)).fee
  let b (u v : S31) := Closing.D u v
  let f := Prob.half.combine
  change f c.fee c.fee + (1+(Prob.reciprocal 62).val) +
    f (c.out.eval fun z => a z y) (c.out.eval fun z => a y z) +
    f (c.out.eval fun z => b z y) (c.out.eval fun z => b y z) =
    1+1/62+c.price (fun x => ((V x+F y)+(V y+F x))/2)
  have e (u v : S31) : V u+F v = a u v+b u v := (oriented u v).symm
  simp only [e,f,Step.price,Prob.combine,Prob.half,Prob.reciprocal,div_eq_inv_mul,
    Dist.add,Dist.mul]
  push_cast
  ring

theorem return_shift (y t : S31) (z : S31 ⊕ P31) :
    price (thirtyOne.returned y z) =
    price (thirtyOne.returned t z) + (F y-F t+V y-V t)/2 := by
  cases z with
  | inl x =>
    change price (loose x y) = price (loose x t) + _
    rw [undecided,undecided]
    ring
  | inr p =>
    change price (owed p y) = price (owed p t) + _
    rw [pending,pending]
    simp only [Step.price,div_eq_inv_mul,Dist.add,Dist.mul,Dist.const]
    ring

end
end HeapBounds.Truncation.Concrete.Count.Low
