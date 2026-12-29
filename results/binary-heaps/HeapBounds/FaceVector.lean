import HeapBounds.EdgePrices
import HeapBounds.SmallFields
import HeapBounds.ScoreRollFiltered

/-! Five observations suffice after conditioning on an exposed class.
Compute them simultaneously on the two fifteen-key children. -/
namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge.Face
open Boundary TermCheck.PrefixData
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option Elab.async false

def exposed : Source → Bool
  | .left0 | .left1 | .right0 | .right1 => true
  | _ => false

inductive Col | one | h0 | h1 | h2 | t0
def tag : Col → Tag
  | .one => .unit
  | .h0 => .h0
  | .h1 => .h1
  | .h2 => .h2
  | .t0 => .t0

structure Vec where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  deriving DecidableEq

def get (v : Vec) : Col → ℤ
  | .one => v.a
  | .h0 => v.b
  | .h1 => v.c
  | .h2 => v.d
  | .t0 => v.e

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge.Face
