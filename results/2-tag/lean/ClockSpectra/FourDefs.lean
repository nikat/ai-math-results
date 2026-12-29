import ClockSpectra.Delay
import ClockSpectra.Interleaving

namespace ClockSpectra.Four
inductive Letter where
  | I | D | z | e
  deriving DecidableEq, Repr

open Letter
def table : Table Letter
  | I => [e,z,I,I]
  | D => [D,D,e,z]
  | z => [e]
  | e => []

def integral (p : Mask) : Mask
  | 0 => p 0
  | n+1 => p (n+1) ^^ integral p n

def integIter : Nat → Mask → Mask
  | 0, p => p
  | n+1, p => integral (integIter n p)

def power : Int → Mask → Mask
  | .ofNat n, p => iterate n p
  | .negSucc n, p => integIter (n+1) p

def lights : List Int → Mask
  | [] => zero
  | x :: xs => add (power x pulse) (lights xs)

def toggle (x : Int) (xs : List Int) : List Int :=
  if x ∈ xs then xs.erase x else x :: xs

def pos : List Letter → Int
  | [] => 0
  | I :: w => pos w - 1
  | D :: w => pos w + 1
  | z :: w | e :: w => pos w

def sites : List Letter → List Int
  | [] => []
  | z :: w => toggle (pos w) (sites w)
  | _ :: w => sites w

def right (xs : List Int) : Nat := xs.foldr (fun x a => max x.toNat a) 0
def left (xs : List Int) : Nat := xs.foldr (fun x a => max (-x).toNat a) 0
def radius (xs : List Int) := right xs + left xs

def Dyadic (m : Mask) := ∃ r N : Nat, ∀ j : Nat, N ≤ j → m (j + 2^r) = m j

end ClockSpectra.Four
