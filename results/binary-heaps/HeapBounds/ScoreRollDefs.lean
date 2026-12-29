import HeapBounds.SourceDefs
import HeapBounds.SerialMoments

/-! Four unnormalized marginal score distributions. The last bin
also includes all states whose score exceeds ten. -/
namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge.ScoreRoll
open Boundary
noncomputable section

inductive Kind | left | rest | rightLow | restLow
  deriving DecidableEq

def source (c : Kind) (i : ℕ) (f : S31 → ℝ) : ℝ :=
  match c with
  | .left => bin (leftSide.map Sum.inl) i f
  | .rest => bin residual i f
  | .rightLow => lowBin (rightSide.map Sum.inl) i f
  | .restLow => lowBin residual i f

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge.ScoreRoll
