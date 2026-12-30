module

public import ChainRecovery.Groups

/-!
# Approximating the indicator columns against arbitrary subset weights
-/

@[expose] public section
noncomputable section

open Finset

namespace ChainRecovery

variable {n : ℕ}

open scoped Classical

abbrev Weights (n : ℕ) := Row n → ℝ
abbrev Predict (n : ℕ) := Fin n → Weights n

def bit (j : Fin n) (S : Row n) : ℝ := if j ∈ S then 1 else 0

def mass (C : Row n) (w : Weights n) := ∑ S ∈ C.powerset, w S

def diff (u : Predict n) (I S : Row n) := ∑ j ∈ I, (bit j S - u j S)

def energy (C : Row n) (w : Weights n) (u : Predict n) :=
  ∑ S ∈ C.powerset, w S * ∑ j ∈ C, (bit j S - u j S)^2

def Near (C : Row n) (w : Weights n) (δ : ℝ) (u : Predict n) : Prop :=
  ∀ I ⊆ C, (∑ S ∈ C.powerset, w S * |diff u I S|) ≤ δ * C.card * mass C w

private def direction (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

private theorem direction_mul (x : ℝ) : direction x * x = |x| := by
  unfold direction
  split
  · rw [one_mul, abs_of_nonneg ‹0 ≤ x›]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge ‹¬ 0 ≤ x›)]

private theorem step_sq {a : ℝ} (ha : 0 ≤ a) (x δ s : ℝ) :
    (a - max 0 (x + δ * direction s))^2 ≤
    (a-x)^2 - 2*δ*direction s*(a-x) + δ^2 := by
  set b := x + δ * direction s
  have hs : (a - max 0 b)^2 ≤ (a-b)^2 := by
    by_cases hb : 0 ≤ b
    · rw [max_eq_right hb]
    · rw [max_eq_left (le_of_not_ge hb)]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_ge hb)]
  apply hs.trans
  unfold b direction
  split <;> linarith

private def change (u : Predict n) (δ : ℝ) (I : Row n) (j : Fin n) (S : Row n) :=
  max 0 (u j S + δ * direction (diff u I S))

private def adjust (u : Predict n) (δ : ℝ) (I : Row n) (j : Fin n) : Weights n :=
  if j ∈ I then change u δ I j else u j

private theorem squares (C I : Row n) (hI : I ⊆ C) (u : Predict n) (δ : ℝ) (S : Row n) :
    ∑ j ∈ C, (bit j S - adjust u δ I j S)^2 ≤
    (∑ j ∈ C, (bit j S - u j S)^2) - 2 * δ * |diff u I S| + C.card * δ^2 := by
  calc
    _ ≤ ∑ j ∈ C, ((bit j S - u j S)^2 -
        2*δ*direction (diff u I S)*(if j ∈ I then bit j S - u j S else 0) + δ^2) := by
      apply sum_le_sum
      intro j _
      by_cases hj : j ∈ I
      · simp only [adjust, hj, ↓reduceIte, change]
        exact step_sq (by simp [bit]; split <;> norm_num) _ _ _
      · simp [adjust,hj,sq_nonneg]
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, Finset.sum_ite_mem,
        inter_eq_right.mpr hI, sum_const, nsmul_eq_mul, mul_assoc (2*δ), ← diff,
        direction_mul]

private theorem more_classes (C I : Row n) (u : Predict n) (δ : ℝ) :
    (C.image (adjust u δ I)).card ≤ (C.image u).card * 2 := by
  let t : Weights n → Weights n := fun v S => max 0 (v S + δ * direction (diff u I S))
  have h : C.image (adjust u δ I) ⊆ C.image u ∪ (C.image u).image t := by
    apply image_subset_iff.mpr
    intro j hj
    rw [adjust]
    split
    · exact mem_union_right _ (mem_image_of_mem t (mem_image_of_mem u hj))
    · exact mem_union_left _ (mem_image_of_mem u hj)
  have h' := (card_le_card h).trans (card_union_le _ _)
  rw [mul_two]
  exact h'.trans (Nat.add_le_add_left card_image_le _)

private theorem improve (C : Row n) (w : Weights n) (hw : ∀ S, 0 ≤ w S)
    (δ : ℝ) (hδ : 0 < δ) (u : Predict n) (hu : ¬ Near C w δ u) :
    ∃ I, energy C w (adjust u δ I) + δ^2 * C.card * mass C w < energy C w u := by
  unfold Near at hu
  push Not at hu
  obtain ⟨I, hI, hi⟩ := hu
  refine ⟨I,?_⟩
  have h : energy C w (adjust u δ I) ≤
      energy C w u - 2 * δ * (∑ S ∈ C.powerset, w S * |diff u I S|) +
      C.card * δ^2 * mass C w := by
    unfold energy mass
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro S _
    have hs := mul_le_mul_of_nonneg_left (squares C I hI u δ S) (hw S)
    exact hs.trans (by apply le_of_eq; ring)
  linarith [mul_lt_mul_of_pos_left hi hδ]

theorem approx_columns (C : Row n) (w : Weights n) (hw : ∀ S, 0 ≤ w S)
    (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (hN : 1 ≤ (N : ℝ) * δ^2) :
    ∃ u : Predict n, (∀ j S, 0 ≤ u j S) ∧ (C.image u).card ≤ 2^N ∧ Near C w δ u := by
  by_contra! hn
  let v : Predict n := fun _ _ => 0
  have hv : energy C w v ≤ C.card * mass C w := by
    unfold mass energy
    rw [mul_sum]
    apply sum_le_sum
    intro S _
    rw [mul_comm (C.card : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (hw S)
    calc
      _ ≤ ∑ _ ∈ C, (1 : ℝ) := by
        apply sum_le_sum
        intro i _
        simp [bit,v]
        split <;> norm_num
      _ = _ := by simp
  have step (r : ℕ) (hr : r ≤ N) :
      ∃ u : Predict n, (∀ j S, 0 ≤ u j S) ∧ (C.image u).card ≤ 2^r ∧
       energy C w u + r * (δ^2 * C.card * mass C w) ≤ C.card * mass C w := by
    induction r with
    | zero =>
      refine ⟨v, fun _ _ => le_rfl, ?_, by simpa using hv⟩
      rw [pow_zero]
      exact card_le_one.mpr fun a ha b hb => by
        obtain ⟨i,_,rfl⟩ := mem_image.mp ha
        obtain ⟨j,_,rfl⟩ := mem_image.mp hb
        rfl
    | succ r ih =>
      obtain ⟨u,hu,hc,he⟩ := ih (by omega)
      obtain ⟨I,hI⟩ := improve C w hw δ hδ u (hn u hu (hc.trans (Nat.pow_le_pow_right (by decide) (by omega))))
      refine ⟨adjust u δ I, ?_, ?_, ?_⟩
      · intro j S
        unfold adjust
        split
        · exact le_max_left _ _
        exact hu _ _
      · rw [pow_succ]
        exact (more_classes C I u δ).trans (Nat.mul_le_mul_right _ hc)
      · push_cast
        linarith
  obtain ⟨u,hu,hc,he⟩ := step N le_rfl
  obtain ⟨I,hI⟩ := improve C w hw δ hδ u (hn u hu hc)
  have hM : 0 ≤ mass C w := sum_nonneg fun S _ => hw S
  have hE : 0 ≤ energy C w (adjust u δ I) :=
    sum_nonneg fun S _ => mul_nonneg (hw S) (sum_nonneg fun _ _ => sq_nonneg _)
  have h₁ := mul_le_mul_of_nonneg_right hN (show 0 ≤ (C.card : ℝ) * mass C w by positivity)
  have h₂ : 0 ≤ δ^2 * C.card * mass C w := by positivity
  linarith

end ChainRecovery
