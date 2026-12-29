import HeapBounds.RollTerm

/-! Sixteen scalar expectations suffice to reconstruct the initial
direct table at any pair of marginal ages. -/
namespace HeapBounds.Truncation.Concrete.Count.Roll
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option Elab.async false


inductive Pay
  | normal | zero | inc1 | inc2 | price | vacancy | g0 | g1 | g2
  | adj1 | adj2 | on | oi1 | oi2 | oa1 | oa2
  deriving DecidableEq

def pay : Pay → X → ℝ
  | .normal => normal
  | .zero => H 0
  | .inc1 => inc 1
  | .inc2 => inc 2
  | .price => price
  | .vacancy => vacancy
  | .g0 => Gk 0
  | .g1 => Gk 1
  | .g2 => Gk 2
  | .adj1 => adjust 1
  | .adj2 => adjust 2
  | .on => owedPart normal
  | .oi1 => owedPart (inc 1)
  | .oi2 => owedPart (inc 2)
  | .oa1 => owedPart (adjust 1)
  | .oa2 => owedPart (adjust 2)

def amount (x : X) (i : ℕ) (z : Pay) :=
  walk (low fifteen) (pay z) i x

end
end HeapBounds.Truncation.Concrete.Count.Roll

