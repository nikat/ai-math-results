module

public import ChainRecovery.Graph
public import ChainRecovery.Screen

/-!
# The simultaneous bound for all column sets
-/

@[expose] public section
noncomputable section

open Finset

namespace ChainRecovery

variable {n : ℕ}

namespace Tuning

variable (t : Tuning) (C : Row n) (X : Matrix n)

/-- The state before step m, determined by the preceding rows. -/
def runState : ℕ → State n
  | 0 => start n
  | m + 1 => t.advance C (runState m) (if h : m < n then X ⟨m,h⟩ else ∅)

theorem runState_agree (G : Matrix n) (m : ℕ)
    (h : ∀ j : Fin n, j.val < m → G j = X j) :
    t.runState C G m = t.runState C X m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [runState, runState, ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    by_cases hm : m < n
    · rw [dite_eq_left hm, dite_eq_left hm, h ⟨m, hm⟩ (Nat.lt_succ_self _)]
    · rw [dite_eq_right hm, dite_eq_right hm]

theorem runState_succ (i : Fin n) :
    t.runState C X (i.val+1) = t.advance C (t.runState C X i.val) (X i) := by
  rw [runState, dite_eq_left i.isLt]

theorem weight_pos (S : Row n) (m : ℕ) : 0 < (t.runState C X m).w S := by
  induction m with
  | zero => exact zero_lt_one
  | succ m ih =>
    rw [runState]
    exact mul_pos ih (add_pos_of_pos_of_nonneg zero_lt_one (t.loss_nn C _ _ _))

theorem total_le (m : ℕ) :
    mass C (t.runState C X m).w ≤ 2^C.card * (1 + t.rate)^m := by
  induction m with
  | zero => simp [runState, start, mass, card_powerset]
  | succ m ih =>
    rw [runState]
    refine (t.mass_advance C _ _).trans ?_
    rw [pow_succ, ← mul_assoc, mul_comm (1+t.rate)]
    exact mul_le_mul_of_nonneg_right ih (add_nonneg zero_le_one t.rate_nonneg)

theorem log_bound (S : Row n) (hs : S ⊆ C) :
    Real.log ((t.runState C X n).w S) ≤ C.card + n*t.rate := by
  have hw := t.weight_pos C X S n
  have h : (t.runState C X n).w S ≤ mass C (t.runState C X n).w :=
    single_le_sum (fun T _ => (t.runState C X n).nn T) (mem_powerset.mpr hs)
  have hr := add_pos_of_pos_of_nonneg zero_lt_one t.rate_nonneg
  refine (Real.log_le_log hw (h.trans (t.total_le C X n))).trans ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  apply add_le_add
  · have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith)
  · exact mul_le_mul_of_nonneg_left
      (by linarith [Real.log_le_sub_one_of_pos hr]) (Nat.cast_nonneg _)

private theorem small_log {a : ℝ} (h : 0 ≤ a) (ha : a ≤ 1) :
    a ≤ 2 * Real.log (1+a) := by
  have hp : 0 < 1+a := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.one_sub_inv_le_log_of_pos hp) (by norm_num : (0:ℝ) ≤ 2))
  field_simp
  nlinarith [mul_nonneg h (sub_nonneg.mpr ha)]

def charge (S : Row n) (i : Fin n) : ℝ :=
  t.loss C (t.runState C X i.val) (X i) S

theorem charge_le (S : Row n) (hs : S ⊆ C) (hC : 0 < C.card) :
    (∑ i, t.charge C X S i) ≤ 2*(C.card + n*t.rate) := by
  let F := fun m => Real.log ((t.runState C X m).w S)
  have h0 : F 0 = 0 := Real.log_one
  calc
    _ ≤ ∑ i : Fin n, 2 * (F (i.val+1) - F i.val) := by
      apply sum_le_sum
      intro i _
      have hp := t.weight_pos C X S i.val
      have ha : 0 ≤ t.charge C X S i := t.loss_nn C _ _ _
      have hb : t.charge C X S i ≤ 1 := t.penalty_le C _ _ S hC hs
      have hq := add_pos_of_pos_of_nonneg zero_lt_one ha
      dsimp only [F]
      rw [runState_succ]
      change _ ≤ 2 * (Real.log ((t.runState C X i.val).w S * (1 + t.charge C X S i)) - _)
      rw [Real.log_mul hp.ne' hq.ne', add_sub_cancel_left]
      exact small_log ha hb
    _ ≤ _ := by
      rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun i => F (i+1) - F i) n,
          sum_range_sub, h0, sub_zero]
      exact mul_le_mul_of_nonneg_left (t.log_bound C X S hs) (by norm_num)

def proposal (i : Fin n) : Row n :=
  (t.screen C (t.runState C X i.val)).kept (X i)

theorem proposal_le (S : Row n) (hC : 0 < C.card) (i : Fin n) :
    ((t.proposal C X i ∩ S).card : ℝ) ≤
    t.L * ((X i ∩ S).card : ℝ) + C.card * t.charge C X S i := by
  rw [← sub_le_iff_le_add']
  unfold charge loss penalty
  rw [mul_div_cancel₀ _ (by exact_mod_cast hC.ne' : (C.card:ℝ) ≠ 0)]
  exact le_max_right _ _

theorem proposal_rect (A S : Row n) (hs : S ⊆ C) (hC : 0 < C.card) :
    rect (t.proposal C X) A S ≤ t.L * rect X A S + 2*C.card*(C.card + n*t.rate) := by
  have hsum : (∑ i ∈ A, t.charge C X S i) ≤ 2*(C.card + n*t.rate) :=
    (sum_le_univ_sum_of_nonneg (fun _ => t.loss_nn C _ _ _)).trans (t.charge_le C X S hs hC)
  have h := sum_le_sum (s := A) (fun i _ => t.proposal_le C X S hC i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h
  refine h.trans (add_le_add le_rfl ?_)
  rw [mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)

end Tuning

end ChainRecovery
