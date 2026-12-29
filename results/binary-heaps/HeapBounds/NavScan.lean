import HeapBounds.NavLength
import HeapBounds.VisitPrice

/-! The marginal scan of one child has one active bit. Prefixing
one emitted letter to the payoff is equivalent to appending it to
the child's current word. -/
namespace HeapBounds.Upper.Nav
open Truncation Truncation.Routing Finset
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option Elab.async false


open Truncation.Concrete Guard.Letter

def read (m : ℕ) (w : Word) (active : Bool) (f : Guard.Price) :=
  scan m w (fun z => f (letters z.2)) (active,[])

theorem scanPrefix (m : ℕ) (w : Word) (f : Guard.Price) (b i : Bool) (u : Word) :
    scan m w (fun z => f (letters z.2)) (i,b::u) =
    scan m w (fun z => prefixPrice (if b then H else L) f (letters z.2)) (i,u) := by
  induction w generalizing i u with
  | nil => rfl
  | cons a w ih =>
    cases a <;> cases i <;> simp only [scan,next,emit,Bool.false_eq_true,ite_true,ite_false,
      List.cons_append,ih]

theorem readActive (m : ℕ) (w : Word) (f : Guard.Price) :
    read m (true::w) true f = read m w true (prefixPrice H f) := scanPrefix m w f true true []

theorem readIdle (m : ℕ) (w : Word) (f : Guard.Price) :
    read m (true::w) false f = read m w false f := rfl

theorem readLow (m : ℕ) (w : Word) (f : Guard.Price) :
    read m (false::w) true f =
    ph m * read m w true (prefixPrice H f) +
    pl m * (read m w false (prefixPrice L f) + read m w true (prefixPrice L f)) := by
  simp only [read,scan,next,emit,ite_true,Bool.false_eq_true,ite_false,List.nil_append,scanPrefix]

theorem readAway (m : ℕ) (w : Word) (f : Guard.Price) :
    read m (false::w) false f =
    ph m * read m w false f + pl m * (read m w false f + read m w true f) := rfl

end
end HeapBounds.Upper.Nav
