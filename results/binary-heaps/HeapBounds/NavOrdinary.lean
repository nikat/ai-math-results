import HeapBounds.NavCost
import HeapBounds.NavFixed
import HeapBounds.VisitExpansion

/-! The price for a fresh root and two ordinary groups is the sum of
two routed prices and the state-independent navigation fee. -/
namespace HeapBounds.Upper.Nav
open Truncation Truncation.Routing Truncation.Concrete Guard.Letter Guard.Mark Finset
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option Elab.async false


theorem route_decomposition (m : ℕ) (w : Word) (f g : Guard.Price) :
    Guard.cost m (letters (false::w)) U f g - ph m =
      fee m w + route m (fun u => f (letters u)) w + route m (fun u => g (letters u)) w := by
  have q : lastHigh (false::w) = lastHigh w := by cases w <;> simp [lastHigh]
  rw [(twin m (false::w) f g).2]
  simp only [credit,signal,List.cons_ne_nil,ite_false,q,fee,read,route,List.length_cons,
    Nat.cast_add,Nat.cast_one]
  ring

variable {n v c p : ℕ} (a : Level n v c p) (e : IsEmpty a.Pending)

def price (x : a.S) (w : Word) := (a.machine e).quote x (letters w)

def combine (x y : a.S) : Step a.Next (v+2+1) :=
  (Step.mix Prob.half ((a.upper e).vacant true (.d x y))
    ((a.upper e).vacant true (.d y x))).tests 1

theorem alignment (hn : 1 < n) (x y : a.S) (w : Word) :
    (combine a e x y).price (fun z => (a.joined e).quote z (letters w)) =
      fee n w + route n (price a e x) w + route n (price a e y) w := by
  erw [← route_decomposition n w (a.pay e x) (a.pay e y)]
  erw [combine,Step.tests_price,Step.mix_price,Nat.cast_one,a.close_project e hn]
  have h (r s : a.S) :
      ((a.upper e).vacant true (.d r s)).price (a.predict e (letters w)) =
      Guard.cost n (L::letters w) (D false) (a.pay e r) (a.pay e s) - ph n := by
    erw [Level.vacancy]
    exact congrArg (· - ph n) (a.known_price e hn (letters w) (.d r s) L)
  erw [h,h]
  change _ = Guard.cost n (L::letters w) U (a.pay e x) (a.pay e y) - ph n
  rw [unknownCost]
  unfold Prob.combine
  ring

#print axioms alignment

end
end HeapBounds.Upper.Nav
