import Guard.Restart
import Guard.Positive
import BeeperPA.MarkedPA

/-!
Lift the one-dispatch proofs to the blank run, beginning at time 66.
The seed is [3]. No trailing padding is added in either branch.
Adapted from Mira-Cult, Machine26Stair.lean.
-/

set_option autoImplicit false

namespace Guard
open BeeperPA

def C25 : Nat := 400

def whSeq25 : Nat → Worm.Worm × Int
  | 0     => ([3], -4)
  | j + 1 =>
    let (W, h) := whSeq25 j
    if Worm.isAllZero W then
      ([W.length + 2], h - 2)
    else
      let (Y, z) := Worm.splitTrailingZeros W
      (Worm.cand Y (z + 1), h - 2)

def WSeq25 (j : Nat) : Worm.Worm := (whSeq25 j).1
def hSeq25 (j : Nat) : Int := (whSeq25 j).2

@[simp] theorem WSeq25_zero : WSeq25 0 = [3] := rfl
@[simp] theorem hSeq25_zero : hSeq25 0 = -4 := rfl

private theorem whSeq25_succ (j : Nat) :
    whSeq25 (j + 1) =
      if Worm.isAllZero (WSeq25 j) then
        ([(WSeq25 j).length + 2], hSeq25 j - 2)
      else
        let (Y, z) := Worm.splitTrailingZeros (WSeq25 j)
        (Worm.cand Y (z + 1), hSeq25 j - 2) := rfl

theorem WSeq25_ne_nil : (j : Nat) → WSeq25 j ≠ []
  | 0     => by simp
  | j + 1 => by
    unfold WSeq25
    rw [whSeq25_succ]
    by_cases hall : Worm.isAllZero (WSeq25 j) = true
    · rw [if_pos hall]
      simp
    · rw [if_neg hall]
      have hsp_spec := Worm.splitTrailingZeros_spec (WSeq25 j)
      rcases hsp : Worm.splitTrailingZeros (WSeq25 j) with ⟨Y, z⟩
      rw [hsp] at hsp_spec
      rcases hsp_spec.2 with ⟨_, hall_t, _⟩ | ⟨hstrip, _⟩
      · exact absurd hall_t hall
      · obtain ⟨hYne, _⟩ := Worm.isStripped_iff.mp hstrip
        dsimp only
        intro hnil
        have hl := congrArg List.length hnil
        simp only [List.length_nil] at hl
        unfold Worm.cand at hl
        rw [List.length_append, Worm.wormPred_length] at hl
        have hYlen : 1 ≤ Y.length := by
          cases Y with | nil => exact absurd rfl hYne | cons _ _ => simp
        omega

private theorem pos_bound_le_25 {s : Nat} (hs : 1 ≤ s) :
    C_pos25 * (s + 5) ^ 3 ≤ C25 * (s + 2) ^ 3 := by
  dsimp only [C_pos25, C25]
  have hle : s + 5 ≤ 2 * (s + 2) := by omega
  have hpow : (s + 5) ^ 3 ≤ (2 * (s + 2)) ^ 3 := Nat.pow_le_pow_left hle 3
  have h23 : (2 * (s + 2)) ^ 3 = 8 * (s + 2) ^ 3 := by
    rw [Nat.mul_pow]
  rw [h23] at hpow
  omega

private def StepSpec25 (j dt : Nat) : Prop :=
  1 ≤ dt ∧
  dt ≤ C25 * (Worm.wormSize (WSeq25 j) + 2) ^ 3 ∧
  runFrom M25 dt (D25 (WSeq25 j) (hSeq25 j)) = D25 (WSeq25 (j + 1)) (hSeq25 (j + 1)) ∧
  (Worm.isAllZero (WSeq25 j) = true → ∃ i : Nat, i < dt ∧
    (runFrom M25 i (D25 (WSeq25 j) (hSeq25 j))).state = some qMark25 ∧
    (runFrom M25 i (D25 (WSeq25 j) (hSeq25 j))).tape
      (runFrom M25 i (D25 (WSeq25 j) (hSeq25 j))).head = symMark25) ∧
  (Worm.isAllZero (WSeq25 j) = false → ∀ i : Nat, i < dt →
    ¬ ((runFrom M25 i (D25 (WSeq25 j) (hSeq25 j))).state = some qMark25 ∧
       (runFrom M25 i (D25 (WSeq25 j) (hSeq25 j))).tape
         (runFrom M25 i (D25 (WSeq25 j) (hSeq25 j))).head = symMark25))

private theorem exists_stepDt25 (j : Nat) : ∃ dt : Nat, StepSpec25 j dt := by
  have hne : WSeq25 j ≠ [] := WSeq25_ne_nil j
  have hsp_spec := Worm.splitTrailingZeros_spec (WSeq25 j)
  rcases hsp : Worm.splitTrailingZeros (WSeq25 j) with ⟨Y, z⟩
  rw [hsp] at hsp_spec
  rcases hsp_spec with ⟨hW_eq, ⟨rfl, hall_t, hz_len⟩ | ⟨hstrip, hall_f⟩⟩
  · have hW_rep : WSeq25 j = List.replicate z 0 := by simpa using hW_eq
    have hζ : 1 ≤ z := by
      rw [hz_len]
      cases hW : WSeq25 j with
      | nil => exact absurd hW hne
      | cons _ _ => simp
    have hsz : Worm.wormSize (WSeq25 j) = z := by rw [hW_rep]; simp
    have hnext : whSeq25 (j + 1) = ([(WSeq25 j).length + 2], hSeq25 j - 2) := by
      rw [whSeq25_succ, if_pos hall_t]
    have hW_next : WSeq25 (j + 1) = [z + 2] := by
      have hf := congrArg Prod.fst hnext
      rw [← hz_len] at hf
      exact hf
    have hh_next : hSeq25 (j + 1) = hSeq25 j - 2 := by unfold hSeq25; rw [hnext]; rfl
    obtain ⟨hrun, hbeep⟩ := m25_restart z (hSeq25 j)
    refine ⟨12*z+42, ?_⟩
    unfold StepSpec25
    refine ⟨by omega, ?_, ?_, (fun _ => ?_), (fun hf => by rw [hall_t] at hf; nomatch hf)⟩
    · rw [hsz]
      unfold C25
      have h : z+2 ≤ (z+2)^3 := Nat.le_self_pow (by decide) _
      omega
    · rw [hW_rep, hW_next, hh_next]
      exact hrun
    · rw [hW_rep]
      exact ⟨2*z+6, by omega, hbeep⟩
  · have hnext : whSeq25 (j + 1) = (Worm.cand Y (z + 1), hSeq25 j - 2) := by
      rw [whSeq25_succ, if_neg (by rw [hall_f]; decide), hsp]
    have hW_next : WSeq25 (j + 1) = Worm.cand Y (z + 1) := congrArg Prod.fst hnext
    have hh_next : hSeq25 (j + 1) = hSeq25 j - 2 := by unfold hSeq25; rw [hnext]; rfl
    have hsz1 : 1 ≤ Worm.wormSize (WSeq25 j) := by
      have hl := Worm.length_le_wormSize (WSeq25 j)
      have hlen1 : 1 ≤ (WSeq25 j).length := by
        cases hW : WSeq25 j with | nil => exact absurd hW hne | cons _ _ => simp
      omega
    obtain ⟨dt, hdt1, hdt2, hrun, hquiet⟩ :=
      m25_positive Y z (hSeq25 j) hstrip
    refine ⟨dt, ?_⟩
    unfold StepSpec25
    refine ⟨hdt1, ?_, ?_, (fun ht => by rw [hall_f] at ht; nomatch ht), (fun _ => ?_)⟩
    · rw [← hW_eq] at hdt2
      exact Nat.le_trans hdt2 (pos_bound_le_25 hsz1)
    · rw [hW_eq, hW_next, hh_next]
      exact hrun
    · rw [hW_eq]
      exact hquiet

private noncomputable def stepDt25 (j : Nat) : Nat :=
  Classical.choose (exists_stepDt25 j)

private theorem stepDt25_spec (j : Nat) : StepSpec25 j (stepDt25 j) :=
  Classical.choose_spec (exists_stepDt25 j)

noncomputable def tSeq25 : Nat → Nat
  | 0     => 66
  | j + 1 => tSeq25 j + stepDt25 j

@[simp] theorem tSeq25_zero : tSeq25 0 = 66 := rfl

theorem tSeq25_succ (j : Nat) : tSeq25 (j + 1) = tSeq25 j + stepDt25 j := rfl

theorem m25_run_tSeq25 : (j : Nat) → Spec.run M25 (tSeq25 j) = D25 (WSeq25 j) (hSeq25 j)
  | 0     => m25_cold_boot
  | j + 1 => by
    rw [tSeq25_succ, run_add M25 (tSeq25 j) (stepDt25 j), m25_run_tSeq25 j]
    have hs := stepDt25_spec j
    unfold StepSpec25 at hs
    exact hs.2.2.1

theorem m25_trajectory (j : Nat) :
    Spec.run M25 (tSeq25 j) = D25 (WSeq25 j) (hSeq25 j) ∧
    tSeq25 j < tSeq25 (j + 1) ∧
    tSeq25 (j + 1) - tSeq25 j ≤ C25 * (Worm.wormSize (WSeq25 j) + 2) ^ 3 ∧
    (let (Y, z) := Worm.splitTrailingZeros (WSeq25 j)
     (Worm.isAllZero (WSeq25 j) = true →
        WSeq25 (j + 1) = [(WSeq25 j).length + 2] ∧
        (WSeq25 j).length ≤ tSeq25 j ∧
        (∃ s : Nat, tSeq25 j ≤ s ∧ s < tSeq25 (j + 1) ∧
          (Spec.run M25 s).state = some qMark25 ∧
          (Spec.run M25 s).tape (Spec.run M25 s).head = symMark25)) ∧
     (Worm.isAllZero (WSeq25 j) = false →
        WSeq25 (j + 1) = Worm.cand Y (z + 1) ∧
        (∀ s : Nat, tSeq25 j ≤ s → s < tSeq25 (j + 1) →
          ¬ ((Spec.run M25 s).state = some qMark25 ∧
             (Spec.run M25 s).tape (Spec.run M25 s).head = symMark25)))) := by
  have hrun_j := m25_run_tSeq25 j
  have hs := stepDt25_spec j
  unfold StepSpec25 at hs
  have hsp_spec := Worm.splitTrailingZeros_spec (WSeq25 j)
  rcases hsp : Worm.splitTrailingZeros (WSeq25 j) with ⟨Y, z⟩
  rw [hsp] at hsp_spec
  rcases hs with ⟨hdt_pos, hdt_le, _, hbeep_branch, hquiet_branch⟩
  refine ⟨hrun_j, ?_, ?_, ?_⟩
  · rw [tSeq25_succ]; omega
  · rw [tSeq25_succ, Nat.add_sub_cancel_left]; exact hdt_le
  · dsimp only
    refine ⟨?_, ?_⟩
    · intro hall_t
      rcases hsp_spec with ⟨hW_eq, ⟨rfl, _, hz_len⟩ | ⟨_, hall_f⟩⟩
      · have hW_rep : WSeq25 j = List.replicate z 0 := by simpa using hW_eq
        have hζ : 1 ≤ z := by
          rw [hz_len]
          cases hW : WSeq25 j with
          | nil => exact absurd hW (WSeq25_ne_nil j)
          | cons _ _ => simp
        have hW_next : WSeq25 (j + 1) = [(WSeq25 j).length + 2] := by
          have hnext : whSeq25 (j + 1) = ([(WSeq25 j).length + 2], hSeq25 j - 2) := by
            rw [whSeq25_succ, if_pos hall_t]
          exact congrArg Prod.fst hnext
        have hones : 2 * z + 2 ≤ tSeq25 j := by
          rw [hW_rep] at hrun_j
          exact m25_ones_lower_bound (tSeq25 j) z (hSeq25 j) hζ hrun_j
        have hlen_le : (WSeq25 j).length ≤ tSeq25 j := by omega
        obtain ⟨i, hi_lt, hi_st, hi_tp⟩ := hbeep_branch hall_t
        let s := tSeq25 j + i
        have hs_lo : tSeq25 j ≤ s := by dsimp [s]; omega
        have hs_hi : s < tSeq25 (j + 1) := by dsimp [s]; rw [tSeq25_succ]; omega
        refine ⟨hW_next, hlen_le, s, hs_lo, hs_hi, ?_, ?_⟩
        · dsimp [s]; rw [run_add M25 (tSeq25 j) i, hrun_j]; exact hi_st
        · dsimp [s]; rw [run_add M25 (tSeq25 j) i, hrun_j]; exact hi_tp
      · rw [hall_t] at hall_f; nomatch hall_f
    · intro hall_f
      have hW_next : WSeq25 (j + 1) = Worm.cand Y (z + 1) := by
        have hnext : whSeq25 (j + 1) = (Worm.cand Y (z + 1), hSeq25 j - 2) := by
          rw [whSeq25_succ, if_neg (by rw [hall_f]; decide), hsp]
        exact congrArg Prod.fst hnext
      refine ⟨hW_next, ?_⟩
      intro s hs_lo hs_hi
      rw [tSeq25_succ] at hs_hi
      let d := s - tSeq25 j
      have hs_eq : s = tSeq25 j + d := by dsimp [d]; omega
      have hd_lt : d < stepDt25 j := by dsimp [d]; omega
      rw [hs_eq, run_add M25 (tSeq25 j) d, hrun_j]
      exact hquiet_branch hall_f d hd_lt

noncomputable def sim25 : Worm.SimulatesMarkedPaddedWorm M25 qMark25 symMark25 where
  tDisp := tSeq25
  U := WSeq25
  initSeed := 3
  initPad := 0
  hInitSeed := by decide
  hInitWorm := rfl
  C_step := C25
  d_step := 3
  hStepTime j := ⟨(m25_trajectory j).2.1, (m25_trajectory j).2.2.1⟩
  hPos j hall := by
    have hs := (m25_trajectory j).2.2.2
    cases hsp : Worm.splitTrailingZeros (WSeq25 j) with
    | mk Y z =>
      rw [hsp] at hs
      obtain ⟨hw, hq⟩ := hs.2 hall
      exact ⟨hq, z+1, 0, Nat.le_refl _, by simpa using hw⟩
  hRestart j hall := by
    have hs := (m25_trajectory j).2.2.2
    cases hsp : Worm.splitTrailingZeros (WSeq25 j) with
    | mk Y z =>
      rw [hsp] at hs
      obtain ⟨hw, hlen, hb⟩ := hs.1 hall
      exact ⟨hb, hlen, (WSeq25 j).length + 2, 0, by omega, by simpa using hw⟩

end Guard
