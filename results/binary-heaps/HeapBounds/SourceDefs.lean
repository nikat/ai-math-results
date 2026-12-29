import HeapBounds.EdgeProject

namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge
open Boundary TermCheck.PrefixData
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! Product tests on the eight sources with conditional inputs.
After a low visit only regular, unreserved children survive. Scores
at least ten all have the same effect on the three score filters. -/

def isDirected : Source → Bool
  | .directed => true
  | _ => false

def prob : Source → ℝ
  | .directed => 379/29295
  | .low => Pricing.x
  | .nine => Pricing.z
  | .left0 => Pricing.v * l₀
  | .left1 => Pricing.v * l₁
  | .right0 => Pricing.v * r₀
  | .right1 => Pricing.v * r₁
  | _ => Pricing.v

def weight (s : Source) : ℝ :=
  (if isDirected s then 315*63 else 315*63/31) * prob s

def keep : Source → ℕ → ℕ → Bool
  | .low, i, j => decide (i + j ≤ 8)
  | .nine, i, j => decide (i + j = 9)
  | _, i, j => decide (9 < i + j)

def expose (i : ℕ) (f : S31 → ℝ) (x : S31) :=
  Dist.indicator (Dist.eqClass exposureClass i) (.d x dummy) * f x

def lose (i : ℕ) (f : S31 → ℝ) (x : S31) :=
  (thirtyOne.high true x).out.eval fun z =>
    Dist.indicator (Dist.eqClass losingClass i) (.d z dummy) * f z

def focus : Source → (S31 → ℝ) → S31 → ℝ
  | .directed, f => fun x => (thirtyOne.high true x).out.eval fun z =>
      Dist.indicator Marginal.prefix31 z * f z
  | .left0, f => expose 0 f
  | .left1, f => expose 1 f
  | .right0, f => lose 0 f
  | .right1, f => lose 1 f
  | _, f => f

def slot (i : ℕ) (f : S31 → ℝ) (x : S31) :=
  if min 10 (score31 x) = i then f x else 0

def receive (i : ℕ) (f : S31 → ℝ) : S31 ⊕ P31 → ℝ
  | .inl z => if right31 z then 0 else slot i f z
  | .inr _ => 0

def bin (d : Dist S31) (i : ℕ) (f : S31 → ℝ) :=
  d.eval (slot i f)

def lowBin (d : Dist S31) (i : ℕ) (f : S31 → ℝ) :=
  d.eval fun x => (thirtyOne.low true x).out.eval (receive i f)

def component (s : Source) (d e : Dist S31) (f g : S31 → ℝ) : ℝ :=
  if isDirected s then d.eval (focus s f) * e.eval g
  else ∑ i ∈ Finset.range 11, ∑ j ∈ Finset.range 11,
    if keep s i j then
      lowBin d i (focus s f) * bin e j g + lowBin d i g * bin e j (focus s f)
    else 0

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge
