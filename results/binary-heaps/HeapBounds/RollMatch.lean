import HeapBounds.RollRecoverTags
import HeapBounds.RollOutcome

/-! A single finite cross multiplication for each of the 567 required
entries. Every measure is normalized by its own initial stake. -/
namespace HeapBounds.Truncation.Concrete.Count.Roll.Recover
open Serial.Hist (Group rows eval family size)
open Serial (Tag advance)
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 60000
set_option Elab.async false

def original : Group → Bool
  | .left | .right | .rest => true
  | _ => false

def target (g : Group) := if original g then Serial.Plain.table else Serial.table
def unit (g : Group) := if original g then Serial.Plain.denominator else Serial.denominator

def groups : List Group := [.left,.right,.rest,.picked,.opened,.winner,.loser]
def kinds : List Tag := [.unit,.fee,.reg,.h0,.h1,.h2,.t0,.t1,.t2]

def test (g : Group) (i : ℕ) (z : Tag) :=
  decide (2*factor*(size g:ℤ)*target g (family g) i z =
    unit g*tally outcomes factor g i z)

def suite (g : Group) := (List.range 9).all (fun i => kinds.all (test g i))

theorem tests : groups.all suite = true := by decide +kernel

theorem checked (g : Group) (i : ℕ) (hi : i ≤ 8) (z : Tag) : test g i z = true := by
  have hg : g ∈ groups := by cases g <;> simp [groups]
  have hz : z ∈ kinds := by cases z <;> simp [kinds]
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp tests g hg) i
    (List.mem_range.mpr (by omega))) z hz

theorem convert (h : Settled outcomes factor) (b : Start)
    (g : Group) (i : ℕ) (hi : i ≤ 8) (z : Tag) :
    (target g (family g) i z : ℝ) =
      unit g * Serial.Hist.value g (advance (Serial.value z) i) := by
  have ht : 2 * (factor:ℝ) * size g * target g (family g) i z =
      unit g * (tally outcomes factor g i z:ℝ) := by
    exact_mod_cast of_decide_eq_true (checked g i hi z)
  rw [tally_eq h b g i hi z] at ht
  have hp : 0 < (factor:ℝ) := by exact_mod_cast factor_pos
  have hs : 0 < size g := by cases g <;> decide
  apply mul_left_cancel₀ (show 2*(factor:ℝ)*size g ≠ 0 by positivity)
  rw [ht]
  ring

theorem plain (h : Settled outcomes factor) (b : Start) :
    Serial.Plain.Valid Serial.Plain.table Serial.Plain.denominator := by
  intro c i hi z
  cases c with
  | picked => exact convert h b .left i hi z
  | opened => exact convert h b .right i hi z
  | winner => exact convert h b .rest i hi z
  | loser => simp [Serial.Plain.table,Serial.Plain.measure]

theorem adaptive (h : Settled outcomes factor) (b : Start) :
    Serial.Valid Serial.table Serial.denominator := by
  intro c i hi z
  cases c with
  | picked => exact convert h b .picked i hi z
  | opened => exact convert h b .opened i hi z
  | winner => exact convert h b .winner i hi z
  | loser => exact convert h b .loser i hi z

end
end HeapBounds.Truncation.Concrete.Count.Roll.Recover

#print axioms HeapBounds.Truncation.Concrete.Count.Roll.Recover.plain
#print axioms HeapBounds.Truncation.Concrete.Count.Roll.Recover.adaptive
