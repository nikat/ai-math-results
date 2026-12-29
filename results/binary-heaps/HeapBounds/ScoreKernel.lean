import HeapBounds.Accepted
import HeapBounds.Pools63
import HeapBounds.Collect

/-!
# Generating functions on the concrete visit kernels

The absent scores carry zero weight. A deferred seven has a finite
score. A deferred state higher in the tree cannot enter the score
classes. This distinction matters on the second low call.
-/

namespace HeapBounds.Truncation.Concrete
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

namespace Dist

theorem scale_right {S : Type} (d : Dist S) (f : S → ℝ) (c : ℝ) :
    d.eval (fun x => f x * c) = d.eval f * c := by
  rw [mul_comm (d.eval f),← d.mul]
  exact congrArg d.eval (funext fun _ => mul_comm _ _)

end Dist

namespace Boundary.Series
open Inventory.Lower.ThirtyOne

def lift {S P : Type} (f : S → ℝ) : S ⊕ P → ℝ
  | .inl x => f x
  | .inr _ => 0

def d15 (x y : seven.S) : fifteen.S := seven.dir x y
def u15 (x y : seven.S) : fifteen.S := seven.unknown x y
def d31 (x y : fifteen.S) : thirtyOne.S := fifteen.dir x y
def u31 (x y : fifteen.S) : thirtyOne.S := fifteen.unknown x y

variable (q : ℝ)

def s7 (x : seven.S) : ℝ :=
  match (x : triple.Next) with
  | .inr _ => q ^ score7 x
  | _ => 0

def s15 (x : fifteen.S) : ℝ :=
  match (x : seven.Next) with
  | .inr (.u x y) => s7 q x * s7 q y
  | _ => 0

def s31 (x : thirtyOne.S) : ℝ :=
  match (x : fifteen.Next) with
  | .inr (.u x y) => s15 q x * s15 q y
  | _ => 0

def s63 (x : layer5.S) : ℝ :=
  match (x : thirtyOne.Next) with
  | .inr (.u x y) => s31 q x * s31 q y
  | _ => 0

def v7 (x : seven.S) := (seven.low true x).out.eval (lift (s7 q))
def v15 (x : fifteen.S) := (fifteen.low true x).out.eval (lift (s15 q))
def v31 (x : thirtyOne.S) := (thirtyOne.low true x).out.eval (lift (s31 q))

theorem s15_d (x y : seven.S) : s15 q (d15 x y) = 0 := rfl
theorem s15_u (x y : seven.S) : s15 q (u15 x y) = s7 q x * s7 q y := rfl
theorem s31_d (x y : fifteen.S) : s31 q (d31 x y) = 0 := rfl
theorem s31_u (x y : fifteen.S) : s31 q (u31 x y) = s15 q x * s15 q y := rfl

theorem v15_d (x y : seven.S) : v15 q (d15 x y) = (14/15)*(v7 q x*s7 q y) := by
  have h (z : seven.S ⊕ seven.Pending) : s15 q (seven.returned y z) =
      lift (s7 q) z * s7 q y := by
    cases z
    · rfl
    · exact (zero_mul _).symm
  change (Prob.reciprocal 15).combine ((seven.high true x).out.eval fun _ => 0)
    ((seven.low true x).out.eval fun z => s15 q (seven.returned y z)) = _
  simp only [h,Dist.scale_right,Dist.const,Prob.combine,Prob.reciprocal,v7]
  push_cast
  ring

theorem v15_u (x y : seven.S) :
    v15 q (u15 x y) = (v15 q (d15 x y) + v15 q (d15 y x))/2 := by
  change Prob.half.combine (v15 q (d15 x y)) (v15 q (d15 y x)) = _
  simp only [Prob.half,Prob.combine,Prob.reciprocal]
  push_cast
  ring

theorem v15_q (x : seven.Pending) (y : seven.S) : v15 q (.inr (.q x y)) = 0 := by
  let lo := (seven.clear false x).out.eval (fun _ => (0:ℝ))
  change Prob.half.combine lo lo = 0
  simp only [lo,Dist.const,Prob.combine,mul_zero,add_zero]

theorem v31_d (x y : fifteen.S) : v31 q (d31 x y) = (30/31)*(v15 q x*s15 q y) := by
  have h (z : fifteen.S ⊕ fifteen.Pending) : s31 q (fifteen.returned y z) =
      lift (s15 q) z * s15 q y := by
    cases z
    · rfl
    · exact (zero_mul _).symm
  change (Prob.reciprocal 31).combine ((fifteen.high true x).out.eval fun _ => 0)
    ((fifteen.low true x).out.eval fun z => s31 q (fifteen.returned y z)) = _
  simp only [h,Dist.scale_right,Dist.const,Prob.combine,Prob.reciprocal,v15]
  push_cast
  ring

theorem v31_u (x y : fifteen.S) :
    v31 q (u31 x y) = (v31 q (d31 x y) + v31 q (d31 y x))/2 := by
  change Prob.half.combine (v31 q (d31 x y)) (v31 q (d31 y x)) = _
  simp only [Prob.half,Prob.combine,Prob.reciprocal]
  push_cast
  ring

theorem v31_q (x : fifteen.Pending) (y : fifteen.S) : v31 q (.inr (.q x y)) = 0 := by
  let lo := (fifteen.clear true x).out.eval (fun _ => (0:ℝ))
  change Prob.half.combine lo lo = 0
  simp only [lo,Dist.const,Prob.combine,mul_zero,add_zero]

theorem v31_e (i : Bool) (x : fifteen.Known) (y : fifteen.S) :
    v31 q (.inl (.e i x y)) = 0 := by
  let hi := (fifteen.J true x).out.eval (fun _ => (0:ℝ))
  let lo := (fifteen.K true x).out.eval (fun _ => (0:ℝ))
  cases i
  · change (Prob.reciprocal 31).combine hi ((Prob.reciprocal 30).combine hi lo) = 0
    simp only [hi,lo,Dist.const,Prob.combine,mul_zero,add_zero]
  · change (Prob.reciprocal 31).combine hi
      ((Prob.reciprocal 30).combine hi ((Prob.reciprocal 15).combine hi lo)) = 0
    simp only [hi,lo,Dist.const,Prob.combine,mul_zero,add_zero]

def weight (x : thirtyOne.S) :=
  if right31 x then (0:ℝ) else if left31 x then 1-rightMass/leftMass else 1

def score (later : Bool) (x : thirtyOne.S) :=
  if later then weight x * v31 q x else s31 q x

def kept (x : fifteen.S) := weight (d31 x (code 0))*v15 q x

theorem kept_eq (x y : fifteen.S) : weight (d31 x y)*v15 q x = kept q x := by
  rcases x with t | (⟨r,s⟩|⟨p,s⟩) <;> rfl

theorem score_d (later : Bool) (x y : fifteen.S) :
    score q later (d31 x y) = if later then (30/31)*(kept q x*s15 q y) else 0 := by
  cases later
  · rfl
  · change weight (d31 x y)*v31 q (d31 x y) = _
    rw [v31_d,ite_eq_left rfl,← kept_eq q x y]
    ring

theorem score_e (later : Bool) (i : Bool) (x : fifteen.Known) (y : fifteen.S) :
    score q later (.inl (.e i x y)) = 0 := by
  cases later
  · rfl
  · simp only [score,ite_true,v31_e,mul_zero]

theorem score_ret (later : Bool) (y : fifteen.S) (z : fifteen.S ⊕ fifteen.Pending) :
    score q later (fifteen.returned y z) =
      if later then (30/31)*(lift (v15 q) z*s15 q y + lift (s15 q) z*v15 q y)/2
      else lift (s15 q) z*s15 q y := by
  cases z with
  | inl x =>
    cases later
    · rfl
    · change 1*v31 q (u31 x y) = _
      rw [v31_u,v31_d,v31_d,ite_eq_left rfl,lift,lift]
      ring
  | inr g =>
    cases later
    · exact (zero_mul _).symm
    · change 1*v31 q (.inr (.q g y)) = _
      rw [v31_q,ite_eq_left rfl]
      simp [lift]

def again (x : fifteen.S) := (fifteen.low true x).out.eval (lift (v15 q))
def surviving (x : fifteen.S) := (fifteen.high true x).out.eval (kept q)
def fill (later : Bool) (t : fifteen.Directed) := (fill31 t).eval (score q later)

theorem ordinary (later : Bool) (x y : fifteen.S) :
    fill q later (.d x y) =
      Score.mergeScore later (v15 q x) (again q x) (surviving q x) (s15 q y) (v15 q y) := by
  change (Prob.reciprocal 31).combine
    ((fifteen.high true x).out.eval fun z => score q later (d31 z y))
    ((fifteen.low true x).out.eval fun z => score q later (fifteen.returned y z)) = _
  cases later <;>
    simp only [score_d,score_ret,Score.mergeScore,Bool.false_eq_true,ite_false,ite_true,
      div_eq_inv_mul,Dist.mul,Dist.scale_right,Dist.add,Dist.const,again,surviving,v15,
      Prob.combine,Prob.reciprocal] <;>
    push_cast <;> ring

end Boundary.Series
end
end HeapBounds.Truncation.Concrete

