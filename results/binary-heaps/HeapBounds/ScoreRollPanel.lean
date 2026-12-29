import HeapBounds.ScoreRollFiltered
import HeapBounds.RollSteps

/-! Finite scores retain only unexposed pairs. We can therefore apply
the two-order recurrence with its guard contribution equal to zero. -/
namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge.ScoreRoll
open Boundary
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option Elab.async false


open Roll (Slips Field share direct31 observe stake prepared prepare phase order valid)
open Roll.Wide (width maximum run scale run_ok)

def free : S31 → Bool
  | .inr (.u _ _) => true
  | _ => false

theorem retained (s : Hist.Rows) (h : s.all (fun p => free p.1) = true)
    (f : S31 → ℝ) (i : ℕ) :
    Hist.eval (Roll.share false (direct31 f i)) s = Hist.eval (advance f (i+1)) s := by
  induction s with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨x,n⟩
    simp only [List.all_cons,Bool.and_eq_true] at h
    rw [Hist.eval,Hist.eval,ih h.2,Roll.split]
    rcases x with (⟨x,y⟩|⟨b,x,y⟩)|(⟨x,y⟩|⟨x,y⟩)
    · exact False.elim (by have := h.1; contradiction)
    · exact False.elim (by have := h.1; contradiction)
    · rw [Roll.guardOnly,add_zero]
    · exact False.elim (by have := h.1; contradiction)

def slips (c : Kind) (i : ℕ) := (prepare false (slice c i)).getD []

def passed (c : Kind) (i : ℕ) :=
  (slice c i).all (fun p => free p.1) && (prepare false (slice c i)).isSome &&
  valid (slips c i) && decide (width (slips c i) ≤ maximum)

def multiplier (m : ℕ) := (31:ℤ)^(2-m)
def raw (c : Kind) (i : ℕ) (z : Field) (m : ℕ) :=
  multiplier m * Roll.Wide.run (slips c i) z m false 0 0

theorem raw_ok (c : Kind) (i : ℕ) (h : passed c i = true)
    (z : Field) (m : ℕ) (hm : m ≤ 2) :
    (raw c i z m:ℝ) =
      Roll.Wide.scale 2 * Hist.eval (advance (Roll.observe z) (m+1)) (slice c i) := by
  simp only [passed,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hf,hp⟩,hv⟩,hw⟩ := h
  have hs : prepare false (slice c i) = some (slips c i) := by
    unfold slips
    cases e : prepare false (slice c i) with
    | none => rw [e] at hp; contradiction
    | some _ => rfl
  have e : order (slips c i) false = slips c i := rfl
  have t : phase z m 0 0 = direct31 (Roll.observe z) m := rfl
  rw [raw,Int.cast_mul,run_ok hv hw z _ _ _ _ (by omega),e,t,
    prepared _ _ _ hs,retained _ hf,Roll.Wide.scale,multiplier]
  push_cast
  have x : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases x with rfl|rfl|rfl <;> norm_num <;> ring

def count : Hist.Rows → ℕ
  | [] => 0
  | (_,n)::t => n + count t

theorem count_ok (t : Hist.Rows) : (count t:ℝ) = Hist.eval (fun _ => 1) t := by
  induction t with
  | nil => simp [count,Hist.eval]
  | cons h t ih =>
    obtain ⟨x,n⟩ := h
    simp [count,Hist.eval,ih]

def tally (c : Kind) (i m : ℕ) : Tag → ℤ
  | .unit => 2*Roll.Wide.scale 2*count (slice c i)
  | .fee => 2*raw c i .fee m
  | .reg => 2*raw c i .reg m
  | .h0 => 2*raw c i .h0 m
  | .h1 => 2*raw c i .h1 m
  | .h2 => 2*raw c i .h2 m
  | .t0 => 2*raw c i .fee m + 2*raw c i .h0 (m+1)
  | .t1 => 2*raw c i .fee m + 4*Roll.Wide.scale 2*count (slice c i) +
      raw c i .h0 (m+1) + raw c i .h1 (m+1) + 2*raw c i .a1 m
  | .t2 => 2*raw c i .fee m + 6*Roll.Wide.scale 2*count (slice c i) +
      raw c i .h0 (m+1) + raw c i .h2 (m+1) + 2*raw c i .a2 m

def test1 (c : Kind) (i m : ℕ) (z : Tag) :=
  decide (2*Roll.Wide.scale 2*Hist.size (group c)*table c i (m+1) z = denom*tally c i m z)

def all1 (c : Kind) (i : ℕ) :=
  passed c i && (List.range 2).all (fun m => tags.all (test1 c i m))

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge.ScoreRoll
