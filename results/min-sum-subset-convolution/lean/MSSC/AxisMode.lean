import MSSC.AxisBounds
import MSSC.AxisStep

/-! Each class determines an affine source address, a stride and
two scaling coefficients. Reversing a class reads the complement
of the given subset and negates the resulting value. -/
namespace MSSC.RAM.Flow.AxisK
open Covering

variable {n β k H W b r i d : Nat} {f g h : Table n} {m t : Mem}
  {j : Tint} {rev : Bool}

def coeff : Tint → Bool → Nat
  | 0, false => 130
  | 0, true => 131
  | 1, false => 131
  | 1, true => 132
  | 2, false => 6
  | 2, true => 3

def bias : Tint → Bool → Int
  | 2, false => 61
  | 2, true => 64
  | _, false => 0
  | _, true => -1

def stride : Tint → Bool → Int
  | 2, false => -3
  | 2, true => 3
  | _, false => 1
  | _, true => -1

def divisor (j : Tint) : Int := if j = 2 then 1 else 2

def sign (j : Tint) (rev : Bool) : Int := if stride j rev < 0 then -1 else 1

def pointer (n : Nat) (j : Tint) (rev : Bool) (i : Nat) : Nat :=
  ((↑(coeff j rev * 2^n : Nat) : Int) + bias j rev + stride j rev * i).toNat

def axis (β : Nat) (f g : Table n) (k : Nat) (h : Table n)
    (j : Tint) (rev : Bool) (i : Index n) :=
  if rev then -roleValue β f g k h j (complement i) else roleValue β f g k h j i

def offset (β i : Nat) : Int := 2^(β+5)*(i : Int)

end MSSC.RAM.Flow.AxisK
