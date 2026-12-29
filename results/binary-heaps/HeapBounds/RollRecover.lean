import HeapBounds.RollTest

/-! Soundness of the final reconstruction. Integrate the surviving
guard and the new direct contribution using their respective initial
histograms, then add the two contributions. -/
namespace HeapBounds.Truncation.Concrete.Count.Roll
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option Elab.async false


namespace Wide
open Serial.Hist (Group rows eval)

theorem eval_step (z : Field) (n : ℕ) (a : Serial.Hist.Rows) :
    eval (guardOnly (observe z) (n+1)) a =
      (2*eval (guardOnly (observe z) n) a +
       29*eval (share true (direct31 (observe z) n)) a)/31 := by
  induction a with
  | nil => simp [Serial.Hist.eval]
  | cons p a ih =>
    rcases p with ⟨x,m⟩
    simp only [Serial.Hist.eval,guard_step,ih]
    ring

theorem guarded_ok (h : start) (g : Group) (z : Field) (n : ℕ) (hn : n ≤ 8) :
    (guarded g z n : ℝ) = scale n * guardCharge g z n := by
  induction n with
  | zero =>
    rw [guarded,Int.cast_mul,h]
  | succ n ih =>
    rw [guarded]
    push_cast
    rw [ih (by omega),stage_ok g true z n (by omega),guardCharge,guardCharge,eval_step]
    unfold scale
    push_cast
    rw [pow_succ]
    ring

theorem eval_split (z : Field) (n : ℕ) (a : Serial.Hist.Rows) :
    eval (Serial.advance (observe z) (n+1)) a =
      eval (share false (direct31 (observe z) n)) a + eval (guardOnly (observe z) n) a := by
  induction a with
  | nil => simp [Serial.Hist.eval]
  | cons p a ih =>
    rcases p with ⟨x,m⟩
    simp only [Serial.Hist.eval,split,ih]
    ring

theorem combined_ok (h : start) (g : Group) (z : Field) (n : ℕ) (hn : n ≤ 8) :
    (combined g z n : ℝ) =
      scale n * eval (Serial.advance (observe z) (n+1)) (rows g) := by
  rw [combined,Int.cast_add,stage_ok g false z n hn,guarded_ok h g z n hn,guardCharge,
    eval_split,mul_add]

theorem scale_pos (i : ℕ) : 0 < (scale i : ℝ) := by
  have e : (0:ℤ) < (stake:ℤ) * charge Small.denom := by decide +kernel
  exact_mod_cast mul_pos e (pow_pos (by decide : 0 < (31:ℤ)) i)

theorem settle (h : start) (ok : passed) : Settled outcomes Roll.factor := by
  intro g z i hi
  have e : scale i * outcomes g z i = Roll.factor * combined g z i :=
    of_decide_eq_true (List.all_eq_true.mp (ok g z) i (List.mem_range.mpr (by omega)))
  have e' := congrArg (fun n : ℤ => (n:ℝ)) e
  simp only [Int.cast_mul,combined_ok h g z i hi] at e'
  apply mul_left_cancel₀ (scale_pos i).ne'
  rw [e']
  ring
end Wide

end
end HeapBounds.Truncation.Concrete.Count.Roll

