import HeapBounds.ScoreRollRows

namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge.ScoreRoll
open Boundary
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option Elab.async false


def afterLow : Kind → Bool
  | .left | .rest => false
  | _ => true

def send (x : S31) (n : ℕ) : Option Hist.Rows :=
  if score31 x < 10 then some [(x,n)] else some []

def regularRow (z : S31 ⊕ P31) (n : ℕ) : Option Hist.Rows :=
  match z with
  | .inr _ => some []
  | .inl y => if right31 y then some [] else send y n

def collect (b : Bool) (x : S31) (n : ℕ) : Option Hist.Rows :=
  if b then (Stake.level31.low true x).run Hist.add regularRow n
  else send x n

def walk (b : Bool) : Hist.Rows → Option Hist.Rows
  | [] => some []
  | (x,n)::t =>
    match collect b x n, walk b t with
    | some a, some s => some (Hist.add a s)
    | _,_ => none

def build (c : Kind) := walk (afterLow c) (Hist.rows (group c))
def check (c : Kind) := Stake.check (build c) fun r => Hist.same r (support c)

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge.ScoreRoll
