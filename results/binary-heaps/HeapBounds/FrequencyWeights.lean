import HeapBounds.FrequencyLaw
import HeapBounds.ScoreClasses

namespace HeapBounds.Truncation.Concrete.Count
open Boundary
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 350000

def share (x : thirtyOne.S) :=
  if right31 x then nat 0 else if left31 x then ratio 1 32 (by decide) else nat 1

theorem residual_law (f : thirtyOne.S → ℝ) :
    law31.eval (fun x => (share x).val*f x) = (311/315)*residual.eval f := by
  have s (x : thirtyOne.S) : (share x).val = Series.weight x := by
    cases h : right31 x <;> cases e : left31 x <;>
      norm_num [share,Series.weight,h,e,ratio_val,
        Inventory.Lower.ThirtyOne.left_exact,Inventory.Lower.ThirtyOne.right_exact]
  exact (congrArg law31.eval (funext fun x => congrArg (· * f x) (s x))).trans
    (Series.weight_eq f)

theorem right_law (f : thirtyOne.S → ℝ) :
    law31.eval (fun x => Dist.indicator right31 x*f x) =
    (2/315)*rightSide.eval (fun x => f (.inl x)) := by
  have hr : 0 < law31.probability right31 := by rw [right_probability]; norm_num
  have h := Dist.restore law31 right31 hr (asKnown thirtyOne default31) Sum.inl known_right f
  erw [← Dist.given_eval law31 right31 hr f,right_probability,mul_comm (2/315:ℝ)]
  exact congrArg (· * (2/315)) h.symm

def unpack (f : thirtyOne.S → Part) :=
  mul (ratio 315 311 (by decide)) (all31.run fun x =>
    if right31 x then nat 0 else mul (share x) (f x))

theorem unpack_val (f : thirtyOne.S → Part) :
    (unpack f).val = residual.eval (fun x => (f x).val) := by
  rw [unpack,mul_val,ratio_val,Exact.ok]
  have h (x : thirtyOne.S) :
      (if right31 x then nat 0 else mul (share x) (f x)).val = (share x).val*(f x).val := by
    cases he : right31 x <;> simp [share,he]
  rw [congrArg law31.eval (funext h),residual_law (fun x => (f x).val)]
  push_cast
  ring

end
end HeapBounds.Truncation.Concrete.Count
