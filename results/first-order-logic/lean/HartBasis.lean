import HartBasis.Derivation
import HartBasis.Hexagon

/-!
The cost of a schema and its propositional projection. Each equation
is measured on a representative with an equality forest at each node.
-/
namespace HartBasis
open Hexagon

/-- Count equality edges after choosing a spanning forest at each node.
For an arbitrary unnormalised input this raw count is only an upper bound. -/
def weight : F → Nat
  | .unit => 0
  | .atom .. | .eqv .. => 1
  | .neg x | .ex x => weight x + 1
  | .meet x y => weight x + weight y

def erase : F → T Nat
  | .unit | .eqv .. => .one
  | .atom r _ => .var r
  | .neg x => .not (erase x)
  | .ex x => erase x
  | .meet x y => .and (erase x) (erase y)

theorem erase_ren (f : Nat → Nat) (x : F) : erase (ren f x) = erase x := by
  induction x generalizing f <;> simp_all [ren, erase]

theorem erase_size (x : F) : size (erase x) ≤ weight x := by
  induction x <;> simp_all [size, lits, negs, erase, weight] <;> omega

end HartBasis
