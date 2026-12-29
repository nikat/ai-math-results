import HeapBounds.PairingFive
import HeapBounds.Survive

/-! Classify the output of an ordinary pair after orienting it by
the first comparison. The incoming item is still unobserved. -/
namespace HeapBounds.Inventory.Pairing
open Lower Lower.Sorting Truncation Truncation.Concrete Filter Finset
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option Elab.async false

namespace Transition
variable {n v c p : ℕ} (a : Level n v c p) (e : IsEmpty a.Pending)

def top : ℝ := (Prob.reciprocal (2*n+1)).val
def loose : ℝ := 1 - top (n:=n)

def vacancy (x y : a.S) (f : a.Next → ℝ) :=
  ((a.upper e).vacant true (.d x y)).out.eval f

theorem two (x y : a.S) (f : a.Next → ℝ) :
    vacancy a e x y f =
      top (n:=n) * ((a.machine e).run true x).out.eval (fun u => f (a.dir u y)) +
      loose (n:=n) * ((a.machine e).run false x).out.eval (fun u => f (a.unknown u y)) := by
  let take : a.S ⊕ a.Pending → a.S := Sum.elim id (fun z => (e.false z).elim)
  have eq : (fun z => f (a.returned y z)) = (fun z => f (a.unknown (take z) y)) := by
    funext z
    cases z with
    | inl t => rfl
    | inr g => exact (e.false g).elim
  change top (n:=n) * (a.high true x).out.eval (fun u => f (a.dir u y)) +
      loose (n:=n) * (a.low true x).out.eval (fun u => f (a.returned y u)) = _
  rw [eq]
  rfl

def left (f : a.Next → ℝ) : a.Next → ℝ
  | .inr (.u x y) => f (a.unknown x y)
  | _ => 0

def right (f : a.Next → ℝ) : a.Next → ℝ
  | .inl (.d x y) => f (a.dir x y)
  | _ => 0

def split (q : a.S → Bool) (b : Bool) (f : a.S → a.S → ℝ) : a.Next → ℝ
  | .inr (.u x y) => if q x = b then f x y else 0
  | _ => 0

def law (D : Concrete.Dist a.S) (f : a.Next → ℝ) :=
  D.eval fun x => D.eval fun y => vacancy a e x y f

theorem reverse {α β : Type} [Fintype α] (D : Concrete.Dist α) (E : Concrete.Dist β)
    (f : α → β → ℝ) :
    D.eval (fun x => E.eval (f x)) = E.eval (fun y => D.eval (fun x => f x y)) := by
  classical
  have hx (s : Finset α) :
      (∑ i ∈ s, E.eval (f i) * D.eval (point i)) =
        E.eval (fun y => ∑ i ∈ s, f i y * D.eval (point i)) := by
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty, Dist.const]
    | @insert i t hi ih =>
      simp only [sum_insert hi,Dist.add,ih]
      rw [mul_comm]
      congr 1
      simp_rw [mul_comm (f i _),Dist.mul]
  rw [← weights D (fun x => E.eval (f x)),hx]
  simp only [weights]

variable [Fintype a.S]

theorem left_eq (D : Concrete.Dist a.S) (f : a.Next → ℝ) :
    law a e D (left a f) = loose (n:=n) * (a.leftPool e D).eval f := by
  simp only [law,two,left,Level.dir,Level.unknown,Dist.const,mul_zero,zero_add,Dist.mul]
  congr 1
  apply congrArg D.eval
  funext x
  exact reverse D ((a.machine e).run false x).out (fun y u => f (a.unknown u y))

def directed (D : Concrete.Dist a.S) : Concrete.Dist a.Next := (a.rightPool D).map Sum.inl

theorem right_eq (D : Concrete.Dist a.S) (f : a.Next → ℝ) :
    law a e D (right a f) = top (n:=n) * (directed a D).eval f := by
  simp only [law,two,right,Level.dir,Level.unknown,Dist.const,mul_zero,add_zero,Dist.mul]
  congr 1
  apply congrArg D.eval
  funext x
  exact reverse D ((a.machine e).run true x).out (fun y u => f (a.dir u y))

end Transition
end
end HeapBounds.Inventory.Pairing
