import HeapBounds.ScoreRollChecked
import HeapBounds.ScoreRollProject
import HeapBounds.ScoreRollData
import HeapBounds.FirstSum
import HeapBounds.RollMatch

namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge.ScoreRoll
open Boundary
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option Elab.async false


theorem filtered (c : Kind) (i : ℕ) (hi : i < 10) (f : S31 → ℝ) :
    (Hist.size (group c):ℝ) * source c i f = Hist.eval f (slice c i) :=
  with_check c (checked c) i hi f

def kinds : List Kind := [.left,.rest,.rightLow,.restLow]
theorem member (c : Kind) : c ∈ kinds := by cases c <;> simp [kinds]

def tags := Roll.Recover.kinds
theorem tagged (z : Tag) : z ∈ tags := by cases z <;> simp [tags,Roll.Recover.kinds]

def test0 (c : Kind) (i : ℕ) (z : Tag) :=
  match Roll.First.sum (fun x => (Roll.First.amountV z x).part) (slice c i) with
  | none => false
  | some a => decide ((a:ℤ) * denom = Hist.size (group c) * table c i 0 z)

def all0 (c : Kind) (i : ℕ) := tags.all (test0 c i)

theorem begin_ok (c : Kind) (i : ℕ) (hi : i < 10) (z : Tag) (h : all0 c i = true) :
    (table c i 0 z : ℝ) = denom * source c i (advance (Serial.value z) 0) := by
  have w := List.all_eq_true.mp h z (tagged z)
  rw [test0] at w
  split at w
  · contradiction
  · rename_i a e
    have hw : (a:ℝ) * denom = Hist.size (group c) * table c i 0 z := by
      exact_mod_cast of_decide_eq_true w
    rw [Roll.First.sum_ok (Roll.First.amountV z) _ e,← filtered c i hi] at hw
    have hs : 0 < Hist.size (group c) := by cases c <;> decide
    apply mul_left_cancel₀ (show (Hist.size (group c):ℝ) ≠ 0 by positivity)
    rw [← hw,advance]
    ring

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge.ScoreRoll
