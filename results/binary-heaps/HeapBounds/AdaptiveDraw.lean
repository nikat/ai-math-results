import HeapBounds.HighProjection
import HeapBounds.FrequencyWeights
import HeapBounds.FiniteLaw
import HeapBounds.FrequencySide

namespace HeapBounds.Truncation.Concrete.Count.Adaptive
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! Payoffs on eligible pairs are evaluated with the original joint
conditioning. The touched child must be the reserved side. -/
abbrev Pay := thirtyOne.Known → ℝ

def receive (f : Pay) : Option thirtyOne.Known → ℝ
  | some x => f x
  | none => 0

def award (f g : Pay) : Option thirtyOne.Pair → ℝ
  | some x => f x.1 * g x.2
  | none => 0

def winner (f : Pay) (x : thirtyOne.S) := (onWinner x).eval (receive f)
def gated (g : Pay) (y : thirtyOne.S) :=
  if right31 y then g (asKnown thirtyOne default31 y) else 0

def taken (g : Pay) : thirtyOne.S ⊕ thirtyOne.Pending → ℝ
  | .inl x => gated g x
  | .inr _ => 0

def loser (g : Pay) (x : thirtyOne.S) := (thirtyOne.low true x).out.eval (taken g)

def receipt (f g : Pay) (z : thirtyOne.Next) := (firstDraw z).eval (award f g)
def directed (f g : Pay) (t : thirtyOne.Directed) :=
  (unsealed.vacant true t).out.eval (receipt f g)

variable (f g : Pay)

theorem ordered (x y : thirtyOne.S) :
    (onOrdered x y).eval (award f g) = winner f x * gated g y := by
  by_cases hy : right31 y = true
  · have e (z : Option thirtyOne.Known) :
        award f g (z.map fun a => (a,asKnown thirtyOne default31 y)) =
          receive f z * g (asKnown thirtyOne default31 y) := by cases z <;> simp [award,receive]
    simp only [winner,gated,onOrdered,hy,ite_true,Dist.map]
    erw [funext e,Dist.scale_right]
  · simp [onOrdered,hy,Dist.point,award,gated]

theorem returned (y : thirtyOne.S) (hy : right31 y = false)
    (z : thirtyOne.S ⊕ thirtyOne.Pending) :
    receipt f g (thirtyOne.returned y z) = (winner f y / 2) * taken g z := by
  cases z with
  | inl x =>
    change Prob.half.combine ((onOrdered x y).eval (award f g))
      ((onOrdered y x).eval (award f g)) = _
    rw [ordered,ordered,fair_eq]
    cases hx : right31 x <;> simp [gated,hy,taken,hx]
    ring
  | inr p =>
    change (0:ℝ) = _ * 0
    simp

theorem ordinary (x y : thirtyOne.S) (hy : right31 y = false) :
    directed f g (.d x y) = (31/63) * winner f y * loser g x := by
  change (Prob.reciprocal 63).combine
    ((thirtyOne.high true x).out.eval fun _ => 0)
    ((thirtyOne.low true x).out.eval fun z => receipt f g (thirtyOne.returned y z)) = _
  rw [funext (returned f g y hy),Dist.const,Dist.mul]
  simp only [loser,Prob.combine,Prob.reciprocal]
  push_cast
  ring

theorem guard (b : Bool) (x : thirtyOne.Known) (y : thirtyOne.S) :
    directed f g (.e b x y) = 0 := by
  let hi := (thirtyOne.J true x).out.eval fun _ => (0:ℝ)
  let lo := (thirtyOne.K true x).out.eval fun _ => (0:ℝ)
  cases b
  · change (Prob.reciprocal 63).combine hi ((Prob.reciprocal 62).combine hi lo) = 0
    simp only [hi,lo,Dist.const,Prob.combine,mul_zero,add_zero]
  · change (Prob.reciprocal 63).combine hi
      ((Prob.reciprocal 62).combine hi ((Prob.reciprocal 31).combine hi lo)) = 0
    simp only [hi,lo,Dist.const,Prob.combine,mul_zero,add_zero]

theorem picked (l r : thirtyOne.Known) (hl : left31 (.inl l) = true) :
    (selected (l,r)).eval (receipt f g) =
    (1/2) * (31/63 * winner f (.inl l) * loser g (.inl r)) := by
  change Prob.half.combine ((Prob.ratio 30 61 (by decide)).combine
    (directed f g (.e false l (.inl r))) (directed f g (.e true r (.inl l))))
    (directed f g (.d (.inl r) (.inl l))) = _
  erw [guard,guard,ordinary f g (.inl r) (.inl l) (separate31 _ hl),fair_eq]
  simp [Prob.combine]
  ring

end
end HeapBounds.Truncation.Concrete.Count.Adaptive
