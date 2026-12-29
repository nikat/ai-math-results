import ClockSpectra.Interleaving
import ClockSpectra.Streams

/-! The family with linearly growing optimal cost in Section 5. -/
namespace ClockSpectra.Reflect
inductive Letter where
  | X | Y | E
  deriving DecidableEq, Repr

open Letter

def table (m : Nat) : Table Letter
  | E => []
  | Y => [E,Y,E]
  | X => if m % 2 = 0 then List.replicate m Y ++ [X,X,E]
         else E :: (List.replicate m Y ++ [X,X])

def bits (n : Int) : Mask
  | 0 => decide (n % 2 = 1)
  | j+1 => bits (n/2) j

def omegaMask : Mask := fun _ => true

def witness (m : Nat) : List Letter := List.replicate (2*m) Y ++ [X,X,E]

end ClockSpectra.Reflect
