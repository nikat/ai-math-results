import DualColoring.Slots

/-!
# Scalar input encoding of a local clique test
-/

namespace DualColoring.RAM

open Lean.Grind

/-- Encode a Boolean as a field element. -/
def bit {F : Type} [CommSemiring F] (b : Bool) : F := if b then 1 else 0

/-- The extra index t denotes the root. -/
def node {G : Graph} {v N t : Nat} (J : Slots G v N t) (i : Nat) : Nat :=
  if i = t then v else J.points[i]?.getD 0

end DualColoring.RAM
