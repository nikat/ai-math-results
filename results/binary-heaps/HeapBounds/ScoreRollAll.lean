import HeapBounds.ScoreRollTotals
import HeapBounds.ScoreRollFiltered
import HeapBounds.FromSources
import HeapBounds.FreeFold

namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge.ScoreRoll
open Boundary
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option Elab.async false


def common := Plain.denominator * Serial.denominator

def sumTarget (c : Kind) (a : ℕ) (z : Tag) : ℤ :=
  match c with
  | .left => Serial.denominator * Plain.table .picked a z
  | .rest => Serial.denominator * Plain.table .winner a z
  | .rightLow => Serial.denominator * Plain.table .opened (a+1) z -
      Plain.denominator * Serial.table .opened a z
  | .restLow => Serial.denominator * Plain.table .winner (a+1) z -
      Plain.denominator * Serial.table .loser a z

theorem sumTarget_ok (c : Kind) (a : ℕ) (ha : a ≤ 2) (z : Tag) :
    (sumTarget c a z : ℝ) = common * total c (advance (Serial.value z) a) := by
  have p (g : Adaptive.Family) := Roll.ordinary_ok g a (by omega) z
  have q (g : Adaptive.Family) := Roll.ordinary_ok g (a+1) (by omega) z
  have r (g : Adaptive.Family) := Roll.adaptive_ok g a (by omega) z
  have eq : advance (advance (Serial.value z) a) 1 = advance (Serial.value z) (a+1) := rfl
  cases c <;> simp only [sumTarget,total,common,Int.cast_sub,Int.cast_mul,eq]
  · rw [p]
    change _ * (_ * Plain.measure .picked a z) = _ * Plain.measure .picked a z
    ring
  · rw [p]
    change _ * (_ * Plain.measure .winner a z) = _ * Plain.measure .winner a z
    ring
  · rw [q,r]
    change _ = _ * (Plain.measure .opened (a+1) z - Adaptive.measure .opened (factor a z))
    ring
  · rw [q,r]
    change _ = _ * (Plain.measure .winner (a+1) z - Adaptive.measure .loser (factor a z))
    ring

def summed (c : Kind) (a : ℕ) (z : Tag) :=
  decide (common * Free.scan (fun i => table c i a z) 11 = denom * sumTarget c a z)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 15000000 in
theorem all_sums :
    kinds.all (fun c => (List.range 3).all fun a => tags.all (summed c a)) = true := by
  decide +kernel

theorem sum_ok (c : Kind) (a : ℕ) (ha : a ≤ 2) (z : Tag) :
    (∑ i ∈ Finset.range 11, (table c i a z:ℝ)) =
      denom * ∑ i ∈ Finset.range 11, source c i (advance (Serial.value z) a) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp all_sums
    c (member c)) a (List.mem_range.mpr (by omega))) z (tagged z)
  have v : (common:ℝ) * Free.scan (fun i => table c i a z) 11 = denom * (sumTarget c a z:ℝ) := by
    exact_mod_cast of_decide_eq_true h
  rw [Free.scan_eq,sumTarget_ok c a ha,← total_eq,mul_left_comm] at v
  apply mul_left_cancel₀ (show (common:ℝ) ≠ 0 by exact_mod_cast (show common ≠ 0 by decide))
  simpa only [mul_left_comm] using v

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge.ScoreRoll
