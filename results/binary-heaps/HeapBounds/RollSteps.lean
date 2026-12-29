import HeapBounds.RollJoin
import HeapBounds.RollPrepared
import HeapBounds.SmallAges

/-! Arithmetic recurrence for the whole population on the two
orientations of the low panel. -/
namespace HeapBounds.Truncation.Concrete.Count.Roll
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option Elab.async false


namespace Wide
open Serial.Hist (Group rows eval)

def run (s : Slips) (z : Field) : ℕ → Bool → ℕ → ℕ → ℤ
  | 0,b,i,j => entry s z b i j
  | m+1,b,i,j =>
      run s z m b i j + 15*(run s z m b (i+1) j + run s z m (!b) j (i+1))

theorem run_ok {s : Slips} (hs : valid s = true) (hw : width s ≤ maximum)
    (z : Field) (m : ℕ) (b : Bool) (i j : ℕ) (h : i+j+m ≤ 8) :
    (run s z m b i j : ℝ) =
      (31:ℝ)^m * charge Small.denom * bill (phase z m i j) (order s b) := by
  induction m generalizing b i j with
  | zero =>
    have hi : i ≤ 8 := by omega
    have hj : j ≤ 8 := by omega
    rw [run,entry_eq _ _ _ hi hj hw,total_eq Small.sound (reverse_valid hs _) z hi hj,
      pow_zero,one_mul]
  | succ m ih =>
    rw [run,bill_step,backward_order]
    push_cast
    rw [ih b i j (by omega),ih b (i+1) j (by omega),ih (!b) j (i+1) (by omega),
      pow_succ]
    ring

def stage (g : Group) (r : Bool) (z : Field) (n : ℕ) :=
  run (preparedRows g r) z n false 0 0

def scale (n : ℕ) : ℤ := (stake : ℤ) * charge Small.denom * 31^n

theorem bound (g : Group) (r : Bool) : width (preparedRows g r) ≤ maximum := by
  set_option maxRecDepth 150000 in
  set_option maxHeartbeats 50000000 in
  set_option exponentiation.threshold 1024 in
  cases g <;> cases r <;> decide +kernel

theorem stage_ok (g : Group) (r : Bool) (z : Field) (n : ℕ) (hn : n ≤ 8) :
    (stage g r z n : ℝ) =
      scale n * eval (share r (direct31 (observe z) n)) (rows g) := by
  have e : order (preparedRows g r) false = preparedRows g r := rfl
  have h : phase z n 0 0 = direct31 (observe z) n := rfl
  rw [stage,run_ok (preparedValid g r) (bound g r) z _ _ _ _ (by omega),e,h,
    prepared _ _ _ (preparedExact g r),scale]
  push_cast
  ring

end Wide

end
end HeapBounds.Truncation.Concrete.Count.Roll

