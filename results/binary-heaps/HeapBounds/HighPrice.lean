import HeapBounds.HighBalance
import HeapBounds.FiniteLaw

/-!
# Exact single-output checks for the ordinary high prices

The rational equality is evaluated against the original unfiltered
law31. Every token can alternatively be evaluated in isolation.
-/
namespace HeapBounds.Truncation.Concrete.Count.High
open Boundary
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 600000
set_option Elab.async false

def projectionV (k : ℕ) (x : thirtyOne.S) : Value (projection k x) :=
  let a : Value ((32:ℝ)/63) := ratioV 32 63 (by decide)
  let b : Value ((31:ℝ)/63) := ratioV 31 63 (by decide)
  ((amount k (.d x Closing.fixed)).plus (a.times (Closing.bottom.endFee x))).plus
    (b.times (upValue k x))

def row (k : ℕ) (t : Token) : Value ((output t).eval (projection k)) :=
  Value.mean (Finite.outputLaw t) (projectionV k)

def full (k : ℕ) : Value (law31.eval (projection k)) :=
  Value.mean Finite.all31 (projectionV k)

theorem row_value (k : ℕ) (t : Token) (i j : ℕ) (hp : 0 < j)
    (h : check (row k t).part i j = true) :
    (output t).eval (projection k) = (i:ℝ)/j := value_check (row k t) hp h

theorem full_value (k i j : ℕ) (hp : 0 < j)
    (h : check (full k).part i j = true) :
    law31.eval (projection k) = (i:ℝ)/j := value_check (full k) hp h

end
end HeapBounds.Truncation.Concrete.Count.High
