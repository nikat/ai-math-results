import HeapBounds.ScoreRollPanel

namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge.ScoreRoll
open Boundary
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option Elab.async false


open Roll (Field)
open Roll.Wide
theorem tally_ok (c : Kind) (i : ℕ) (h : passed c i = true)
    (m : ℕ) (hm : m < 2) (z : Tag) :
    (tally c i m z : ℝ) = 2 * Roll.Wide.scale 2 *
       Hist.eval (advance (Serial.value z) (m+1)) (slice c i) := by
  have u := count_ok (slice c i)
  have s (a : Field) := raw_ok c i h a m (by omega)
  have t (a : Field) := raw_ok c i h a (m+1) (by omega)
  cases z
  · simp only [tally,Serial.value,funext (Roll.Recover.constant 1 (m+1))]
    push_cast
    rw [u]
  · simp only [tally,Serial.value]
    push_cast
    rw [s .fee,Roll.observe]
    ring
  · simp only [tally,Serial.value]
    push_cast
    rw [s .reg,Roll.observe]
    ring
  · simp only [tally,Serial.value]
    push_cast
    rw [s .h0,Roll.observe]
    ring
  · simp only [tally,Serial.value]
    push_cast
    rw [s .h1,Roll.observe]
    ring
  · simp only [tally,Serial.value]
    push_cast
    rw [s .h2,Roll.observe]
    ring
  · simp only [tally,Serial.value]
    push_cast
    rw [s .fee,t .h0,funext (Roll.Recover.last_zero (m+1)),Roll.Recover.addition]
    simp only [Roll.observe]
    ring
  · simp only [tally,Serial.value]
    push_cast
    rw [s .fee,t .h0,t .h1,s .a1,Roll.Recover.terminal,u]
    simp only [Roll.observe,Serial.gap,one_ne_zero,ite_false,Nat.cast_one]
    ring
  · simp only [tally,Serial.value]
    push_cast
    rw [s .fee,t .h0,t .h2,s .a2,Roll.Recover.terminal,u]
    norm_num [Roll.observe,Serial.gap]
    ring


theorem positive_ok (c : Kind) (i : ℕ) (hi : i < 10) (z : Tag) (m : ℕ)
    (hm : m < 2) (h : all1 c i = true) :
    (table c i (m+1) z : ℝ) = denom * source c i (advance (Serial.value z) (m+1)) := by
  rw [all1,Bool.and_eq_true] at h
  have v := List.all_eq_true.mp (List.all_eq_true.mp h.2 m (List.mem_range.mpr hm)) z (tagged z)
  have e : 2*(Roll.Wide.scale 2:ℝ)*Hist.size (group c)*table c i (m+1) z =
      denom*(tally c i m z:ℝ) := by exact_mod_cast of_decide_eq_true v
  rw [tally_ok _ _ h.1 _ hm,← filtered c i hi] at e
  have hs : 0 < Hist.size (group c) := by cases c <;> decide
  have hd : 0 < Roll.Wide.scale 2 := by decide
  apply mul_left_cancel₀ (show 2*(Roll.Wide.scale 2:ℝ)*Hist.size (group c) ≠ 0 by positivity)
  rw [e]
  ring

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge.ScoreRoll
