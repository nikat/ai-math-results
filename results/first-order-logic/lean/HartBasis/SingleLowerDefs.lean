import HartBasis

namespace HartBasis.SingleLower

open Hexagon

/-- Boolean meet with an arbitrary unary operation in place of negation. -/
def dv {α : Type} (n : Bool → Bool) (f : α → Bool) : T α → Bool
  | .one => true
  | .var x => f x
  | .and a b => dv n f a && dv n f b
  | .not a => n (dv n f a)

/-- The code is injective on all symbols that occur in the formula. -/
def slots (code : Nat → Bool) (decode : Bool → Nat) : F → Prop
  | .unit | .eqv .. => True
  | .atom r _ => decode (code r) = r
  | .meet x y => slots code decode x ∧ slots code decode y
  | .neg x | .ex x => slots code decode x

/-- Count equality atoms in the chosen forest representative. -/
def edges : F → Nat
  | .unit | .atom .. => 0
  | .eqv .. => 1
  | .meet x y => edges x + edges y
  | .neg x | .ex x => edges x

def binders : F → Nat
  | .unit | .atom .. | .eqv .. => 0
  | .meet x y => binders x + binders y
  | .neg x => binders x
  | .ex x => binders x + 1

theorem splitWeight (x : F) : weight x = size (erase x) + edges x + binders x := by
  induction x <;> simp_all [weight, size, lits, negs, erase, edges, binders] <;> omega

end HartBasis.SingleLower
