module

public import ChainRecovery.Columns

/-!
# Choosing each batch without seeing the next row
-/

@[expose] public section
noncomputable section

open Finset

namespace ChainRecovery

variable {n : ℕ}

open scoped Classical

structure Tuning where
  L : ℕ
  δ : ℝ
  N : ℕ
  hL : 0 < L
  hδ : 0 < δ
  hN : 1 ≤ (N : ℝ) * δ^2

structure State (n : ℕ) where
  w : Weights n
  nn : ∀ S, 0 ≤ w S

def start (n : ℕ) : State n := ⟨fun _ => 1, fun _ => zero_le_one⟩

namespace Tuning

variable (t : Tuning) (C : Row n)

def rate : ℝ := (t.L+1) * t.δ

theorem rate_nonneg : 0 ≤ t.rate := mul_nonneg (by positivity) t.hδ.le

/-- Per-column-set excess, divided by the size of the current chunk. -/
def penalty (Y X S : Row n) : ℝ :=
  max 0 (((Y ∩ S).card : ℝ) - t.L * (X ∩ S).card) / C.card

theorem penalty_nn (Y X S : Row n) : 0 ≤ t.penalty C Y X S :=
  div_nonneg (le_max_left _ _) (Nat.cast_nonneg _)

theorem penalty_le (Y X S : Row n) (hC : 0 < C.card) (hs : S ⊆ C) :
    t.penalty C Y X S ≤ 1 := by
  apply (div_le_iff₀ (by exact_mod_cast hC : (0:ℝ) < C.card)).mpr
  rw [one_mul]
  apply max_le (Nat.cast_nonneg _)
  have hys : Y ∩ S ⊆ C := inter_subset_right.trans hs
  exact (sub_le_self _ (by positivity)).trans (by exact_mod_cast card_le_card hys)

private theorem diff_eq (u : Predict n) (I S : Row n) :
    diff u I S = ((I ∩ S).card : ℝ) - ∑ j ∈ I, u j S := by
  simp [diff, bit, sum_sub_distrib]

private theorem estimate (p : Division C t.L) (u : Predict n) (hu : ∀ j S, 0 ≤ u j S)
    (hc : p.Uniform u) (X S : Row n) (hs : S ⊆ C) :
    max 0 (((p.kept X ∩ S).card : ℝ) - t.L * (X ∩ S).card) ≤
    |diff u (p.kept X) S| + t.L * |diff u (X ∩ C) S| := by
  have h := p.kept_sum (u := fun j => u j S)
    (fun g hg i hi j hj => congrFun (hc g hg i hi j hj) S) (fun i => hu i S) X
  refine max_le (by positivity) ?_
  have hi := le_abs_self (diff u (p.kept X) S)
  have hj := mul_le_mul_of_nonneg_left (neg_le_abs (diff u (X ∩ C) S))
    (Nat.cast_nonneg t.L : (0:ℝ) ≤ t.L)
  have hcs : X ∩ C ∩ S = X ∩ S := by rw [inter_assoc, inter_eq_right.mpr hs]
  rw [diff_eq] at hi
  rw [diff_eq, hcs] at hj
  rw [diff_eq, diff_eq, hcs]
  linarith

theorem screen_exists (w : State n) :
    ∃ p : Division C t.L, p.groups.card * t.L ≤ C.card + 2^t.N * t.L ∧
    ∀ X, (∑ S ∈ C.powerset, w.w S * t.penalty C (p.kept X) X S) ≤
        t.rate * mass C w.w := by
  obtain ⟨u,hu,hn,hnear⟩ := approx_columns C w.w w.nn t.δ t.hδ t.N t.hN
  obtain ⟨p,hp,hc⟩ := Division.exists_uniform C u t.hL
  refine ⟨p,hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right t.L hn) _),?_⟩
  intro X
  have hx := hnear (X ∩ C) inter_subset_right
  have hy := hnear _ (p.kept_sub X)
  have hw : 0 ≤ mass C w.w := sum_nonneg fun S _ => w.nn S
  by_cases hC : 0 < C.card
  · simp only [penalty, div_eq_mul_inv, ← sum_mul, ← mul_assoc]
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (by exact_mod_cast hC : (0:ℝ) < C.card)).mpr
    calc
      _ ≤ ∑ S ∈ C.powerset, w.w S * (|diff u (p.kept X) S| +
          t.L * |diff u (X ∩ C) S|) := by
        apply sum_le_sum
        intro S hs
        exact mul_le_mul_of_nonneg_left (t.estimate C p u hu hp X S (mem_powerset.mp hs)) (w.nn S)
      _ ≤ _ := by
        simp_rw [mul_add (w.w _), mul_left_comm (w.w _) (t.L : ℝ)]
        rw [sum_add_distrib, ← mul_sum]
        unfold rate
        linarith only [hy, mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg t.L : (0:ℝ) ≤ t.L)]
  · have h0 : C.card = 0 := Nat.eq_zero_of_not_pos hC
    simp only [penalty, h0, Nat.cast_zero, div_zero, mul_zero, sum_const_zero]
    exact mul_nonneg t.rate_nonneg hw

def screen (w : State n) : Division C t.L :=
  Classical.choose (t.screen_exists C w)

theorem screen_count (w : State n) :
    (t.screen C w).groups.card * t.L ≤ C.card + 2^t.N * t.L :=
  (Classical.choose_spec (t.screen_exists C w)).1

def loss (w : State n) (X S : Row n) :=
  t.penalty C ((t.screen C w).kept X) X S

theorem loss_nn (w : State n) (X S : Row n) : 0 ≤ t.loss C w X S :=
  t.penalty_nn C _ _ _

theorem expected_loss (w : State n) (X : Row n) :
    (∑ S ∈ C.powerset, w.w S * t.loss C w X S) ≤ t.rate * mass C w.w :=
  (Classical.choose_spec (t.screen_exists C w)).2 X

def advance (w : State n) (X : Row n) : State n :=
  ⟨fun S => w.w S * (1 + t.loss C w X S),
   fun S => mul_nonneg (w.nn S) (add_nonneg zero_le_one (t.loss_nn C w X S))⟩

theorem mass_advance (w : State n) (X : Row n) :
    mass C (t.advance C w X).w ≤ (1 + t.rate) * mass C w.w := by
  simp only [mass, advance, mul_add, mul_one, sum_add_distrib, add_mul, one_mul]
  exact add_le_add_right (t.expected_loss C w X) _

end Tuning

end ChainRecovery
