import HeapBounds.SmallRead

namespace HeapBounds.Truncation.Concrete.Count.Roll.Small
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! The remaining five columns average checked values over a pending
return and the subsequent clearing lottery. -/

def amountOf (z : Pay) (x : X) (n : ℕ) : Option ℤ :=
  if index x < 240 then some (n * data (index x) z) else none

def returned (z : Pay) : X ⊕ G → ℕ → Option ℤ
  | .inl _,_ => some 0
  | .inr p,n => (Stake.level15.clear true p).run (·+·) (amountOf z) n

def seed : ℕ := (15*14*7*6*3*2)^3

def averageOf (z : Pay) (i : ℕ) := (Stake.level15.low true (unrank i)).run (·+·) (returned z) seed

def FromCore := ∀ i, i < 240 → check i = true

theorem amount_ok (h : FromCore) (z : Pay) (hz : core z = true)
    (x : X) (n : ℕ) (a : ℤ) (e : amountOf z x n = some a) :
    (a:ℝ) = n * (scale * pay z x) := by
  unfold amountOf at e
  split at e
  · rename_i hx
    cases e
    push_cast
    rw [checked (h _ hx) z hz,inverse x hx]
  · contradiction

theorem returned_ok (h : FromCore) (z : Pay) (hz : core z = true)
    (x : X ⊕ G) (n : ℕ) (a : ℤ) (e : returned z x n = some a) :
    (a:ℝ) = n * (scale * reserved (pay z) x) := by
  cases x with
  | inl x =>
    cases e
    simp [reserved]
  | inr p =>
    have t := (Stake.level15.clear true p).ok (fun a : ℤ => (a:ℝ))
      (fun x => scale * pay z x) (fun x y => Int.cast_add _ _) (amount_ok h z hz) e
    rw [Dist.mul] at t
    exact t

theorem average_ok (h : FromCore) (i : ℕ) (z : Pay) (hz : core z = true) (w : Pay)
    (e : averageOf z i = some (seed*data i w)) :
    (data i w : ℝ) = scale * owedPart (pay z) (unrank i) := by
  have t := (Stake.level15.low true (unrank i)).ok (fun a : ℤ => (a:ℝ))
    (fun x => scale * reserved (pay z) x) (fun x y => Int.cast_add _ _) (returned_ok h z hz) e
  rw [Dist.mul] at t
  push_cast at t
  exact mul_left_cancel₀ (by norm_num [seed] : (seed:ℝ) ≠ 0) t

def bills (i : ℕ) := decide (
  averageOf .normal i = some (seed*data i .on) ∧
  averageOf .inc1 i = some (seed*data i .oi1) ∧
  averageOf .inc2 i = some (seed*data i .oi2) ∧
  averageOf .adj1 i = some (seed*data i .oa1) ∧
  averageOf .adj2 i = some (seed*data i .oa2))

end
end HeapBounds.Truncation.Concrete.Count.Roll.Small
