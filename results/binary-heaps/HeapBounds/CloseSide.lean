import HeapBounds.ExactEndpoints

/-!
# Projection of the empty continuation to single 31-key blocks

The completion price is additive even if the first child leaves
an outgoing deferred state. In that case its resolution is included
before adjoining the untouched child.
-/
namespace HeapBounds.Truncation.Concrete.Count
open Boundary
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
namespace Closing

def top : Costed unsealed :=
  (((Costed.tripleCost.next (by decide)).next (by decide)).next (by decide)).next (by decide)

def bottom : Costed thirtyOne :=
  ((Costed.tripleCost.next (by decide)).next (by decide)).next (by decide)

def fixed : thirtyOne.S := .inl default31

def F := thirtyOne.finish
def D (x y : thirtyOne.S) := (unsealed.vacant true (.d x y)).out.eval unsealed.finish
def E (b : Bool) (x : thirtyOne.Known) (y : thirtyOne.S) :=
  (unsealed.vacant true (.e b x y)).out.eval unsealed.finish

theorem no_debt : F fixed = 0 := by
  change (((0:ℝ)+0)+(0+0)) + ((0+0)+(0+0)) = 0
  ring

def due : thirtyOne.S ⊕ thirtyOne.Pending → ℝ
  | .inl x => F x
  | .inr x => (thirtyOne.clear true x).price F

theorem shift (p : Prob) (a b c : ℝ) :
    p.combine (a+c) (b+c) = p.combine a b + c := by unfold Prob.combine; ring

theorem vacant_mean (x y : thirtyOne.S) :
    D x y = (Prob.reciprocal 63).combine
      ((thirtyOne.high true x).out.eval F) ((thirtyOne.low true x).out.eval due) + F y := by
  change (Prob.reciprocal 63).combine
    ((thirtyOne.high true x).out.eval fun z => F z + F y)
    ((thirtyOne.low true x).out.eval fun z => unsealed.finish (thirtyOne.returned y z)) = _
  have eq (z : thirtyOne.S ⊕ thirtyOne.Pending) :
      unsealed.finish (thirtyOne.returned y z) = due z + F y := by cases z <;> rfl
  simp only [eq,Dist.add,Dist.const,shift]

theorem d_split (x y : thirtyOne.S) : D x y = D x fixed + F y := by
  rw [vacant_mean,vacant_mean,no_debt,add_zero]

def knownF (x : thirtyOne.Known) := F (.inl x)
def guardPay (b : Bool) (x : thirtyOne.Known) :=
  let hi := (thirtyOne.J true x).out.eval knownF
  let lo := (thirtyOne.K true x).out.eval F
  (Prob.reciprocal 63).combine hi ((Prob.reciprocal 62).combine hi
    (if b then (Prob.reciprocal 31).combine hi lo else lo))

theorem guard_mean (b : Bool) (x : thirtyOne.Known) (y : thirtyOne.S) :
    E b x y = guardPay b x + F y := by
  let u := (thirtyOne.J true x).out
  let v := (thirtyOne.K true x).out
  let hi := u.eval (fun z => knownF z + F y)
  cases b
  · change (Prob.reciprocal 63).combine hi ((Prob.reciprocal 62).combine hi
      (v.eval fun z => F z + F y)) = _
    simp only [hi,u,v,Dist.add,Dist.const,shift,guardPay,Bool.false_eq_true,ite_false]
  · change (Prob.reciprocal 63).combine hi ((Prob.reciprocal 62).combine hi
      ((Prob.reciprocal 31).combine (u.eval fun z => F y + knownF z)
        (v.eval fun z => F y + F z))) = _
    simp only [hi,u,v,Dist.add,Dist.const,guardPay,ite_true]
    rw [add_comm (F y),add_comm (F y),shift,shift,shift]

theorem e_split (b : Bool) (x : thirtyOne.Known) (y : thirtyOne.S) :
    E b x y = E b x fixed + F y := by
  rw [guard_mean,guard_mean,no_debt,add_zero]

end Closing
end
end HeapBounds.Truncation.Concrete.Count
