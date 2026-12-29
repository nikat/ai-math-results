import HeapBounds.AdaptiveDraw

namespace HeapBounds.Truncation.Concrete.Count.Adaptive
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

def L (f : Pay) := leftSide.eval (fun x => winner f (.inl x))
def R (g : Pay) := rightSide.eval (fun y => loser g (.inl y))
def X (f : Pay) := residual.eval (winner f)
def Y (g : Pay) := residual.eval (loser g)
def mass (f g : Pay) := 2 * L f * R g + 311 * X f * Y g

theorem residual_agree (f g : thirtyOne.S → ℝ)
    (h : ∀ x, right31 x = false → f x = g x) : residual.eval f = residual.eval g := by
  apply mul_left_cancel₀ (by norm_num : (311/315:ℝ) ≠ 0)
  rw [← residual_law,← residual_law]
  apply congrArg law31.eval
  funext x
  cases h' : right31 x
  · rw [h x h']
  · simp [share,h']

variable (f g : Pay)

theorem first_pair :
    leftSide.eval (fun l => rightSide.eval fun r => (selected (l,r)).eval (receipt f g)) =
      (1/2) * (31/63 * L f * R g) := by
  have h (l : thirtyOne.Known) (hl : left31 (.inl l) = true) :
      rightSide.eval (fun r => (selected (l,r)).eval (receipt f g)) =
        (1/2) * (31/63 * winner f (.inl l) * R g) := by
    rw [funext (fun r => picked f g l r hl),Dist.mul,Dist.mul]
    rfl
  erw [High.left_agree _ _ h,Dist.mul,Dist.scale_right,Dist.mul]
  rfl

theorem rest_pair :
    residual.eval (fun x => residual.eval fun y => directed f g (.d x y)) =
      (31/63 * X f * Y g) := by
  have h (x : thirtyOne.S) :
      residual.eval (fun y => directed f g (.d x y)) =
        31/63 * X f * loser g x := by
    erw [residual_agree _ _ (ordinary f g x),Dist.scale_right,Dist.mul]
    rfl
  rw [funext h,Dist.mul]
  rfl

def draw := law63.bind firstDraw

theorem weighted :
    draw.eval (award f g) = (31/(63*315))*mass f g := by
  change (Prob.ratio 4 315 (by decide)).combine
    (leftSide.eval (fun l => rightSide.eval fun r => (selected (l,r)).eval (receipt f g)))
    (residual.eval (fun x => residual.eval fun y => directed f g (.d x y))) = _
  rw [first_pair,rest_pair]
  simp only [mass,Prob.ratio,Prob.combine]
  push_cast
  ring

def one : Pay := fun _ => 1
def total := mass one one

theorem acceptance : draw.probability Option.isSome = (31/(63*315))*total := by
  rw [total,← weighted]
  apply congrArg draw.eval
  funext x
  cases x <;> simp [award,Dist.indicator,one]

theorem product (h : 0 < total) :
    first5.eval (fun t => f t.1 * g t.2) * total = mass f g := by
  have hp : 0 < draw.probability Option.isSome := by rw [acceptance]; positivity
  let k (z : Option thirtyOne.Pair) := z.getD (default31,default31)
  have e (z : Option thirtyOne.Pair) :
      Dist.indicator Option.isSome z * (f (k z).1 * g (k z).2) = award f g z := by
    cases z <;> simp [k,Dist.indicator,award]
  have eq := Dist.given_eval draw Option.isSome hp (fun z => f (k z).1 * g (k z).2)
  rw [funext e,weighted,acceptance] at eq
  apply mul_left_cancel₀ (by norm_num : (31/(63*315):ℝ) ≠ 0)
  rw [← eq]
  change (31/(63*315):ℝ) * (first5.eval _ * total) =
    first5.eval (fun t => f t.1 * g t.2) * _
  ring

end
end HeapBounds.Truncation.Concrete.Count.Adaptive
