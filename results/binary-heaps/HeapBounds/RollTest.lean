import HeapBounds.RollSteps
import HeapBounds.RollOutcome
import HeapBounds.FirstRecord

/-! Compare the recorded outcomes to the integer panel recurrence.
The two scales are kept separate, with no integer division. -/
namespace HeapBounds.Truncation.Concrete.Count.Roll
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option Elab.async false


namespace Wide
open Serial.Hist (Group rows eval)

def guarded (g : Group) (z : Field) : ℕ → ℤ
  | 0 => scale 0 * First.gate0 g z
  | m+1 => 2*guarded g z m + 29*stage g true z m

def guardCharge (g : Group) (z : Field) (m : ℕ) :=
  eval (guardOnly (observe z) m) (rows g)

def start : Prop := ∀ g z, (First.gate0 g z : ℝ) = guardCharge g z 0

def combined (g : Group) (z : Field) (m : ℕ) :=
  stage g false z m + guarded g z m

def check (g : Group) (z : Field) : Bool :=
  (List.range 9).all fun i => decide (scale i * outcomes g z i = Roll.factor * combined g z i)

def passed : Prop := ∀ g z, check g z = true

end Wide

end
end HeapBounds.Truncation.Concrete.Count.Roll

