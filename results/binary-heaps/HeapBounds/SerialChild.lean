import HeapBounds.HighProjection
import HeapBounds.PairProfile

namespace HeapBounds.Truncation.Concrete.Count.Serial
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! The one-child functionals needed by a sequence of low visits
at 63. Resolve the pending child locally before every subsequent low.
For a final high run, record its pending and regular prices separately. -/

def step (x : S31) := (thirtyOne.low true x).bind thirtyOne.resolve
def P (x : S31) := (step x).out
def fee (x : S31) := (step x).fee
def regular := High.regular
def read := High.up

def wait : ℕ → P31 → ℝ
  | 0,p => (thirtyOne.clear true p).price (read 0)
  | k+1,p => (thirtyOne.pendingH true p).price (wait k)

def gap (k : ℕ) : ℝ := if k = 0 then 0 else k+1

def endPay (k : ℕ) : S31 ⊕ P31 → ℝ
  | .inl x => gap k + (read 0 x + read k x)/2
  | .inr p => k + wait k p

def terminal (k : ℕ) (x : S31) := (thirtyOne.low true x).price (endPay k)

def advance (f : S31 → ℝ) : ℕ → S31 → ℝ
  | 0 => f
  | i+1 => fun x => (P x).eval (advance f i)

end
end HeapBounds.Truncation.Concrete.Count.Serial
