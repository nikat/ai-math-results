module

public import ChainRecovery.FixedChain

/-!
# Finite costs and the optimal expected coefficient
-/

@[expose] public section
noncomputable section

open Finset

namespace ChainRecovery

variable {n : ℕ}

variable {k : ℕ}

/-- Explicit query budget, excluding one query for the common minimum. -/
def budget (L k : ℕ) : ℝ :=
  (1/4+8/(L:ℝ))*(k:ℝ)^2 +
  (1+6*(L+1:ℝ)*L)*2^((L*(L+1)^2)^2)*k

theorem budget_eq (l k : ℕ) : (Tuning.tuned l).bound k = budget (l+2) k := by
  rw [Tuning.bound,Tuning.quadratic_term]
  have he : (l+2+1 : ℕ) = l+3 := rfl
  simp only [Tuning.blockSize, Tuning.tuned, budget, he, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  generalize (2:ℝ)^(((l+2)*(l+3)^2)^2) = B
  ring

theorem upper_blocks_known (D : Chain n k) (L : ℕ) (hL : 2 ≤ L) (m : ℝ) :
    ∃ T : Tree n (Matrix k), ∀ f : Table n, D.Maximal f → f (D.sets 0) = m →
      Exact D.decode T f ∧ (T.cost f : ℝ) ≤ budget L k := by
  let l := L-2
  have h : l+2 = L := Nat.sub_add_cancel hL
  obtain ⟨T,hT⟩ := (Tuning.tuned l).known_minimum k m
  refine ⟨D.lift T,?_⟩
  intro f hf hm
  have he : D.compress f ∅ = m := by simpa [Chain.compress,Chain.expand] using hm
  obtain ⟨ho,hc⟩ := hT _ hf.legal he
  exact ⟨D.lift_correct hf _ ho,by rwa [D.lift_cost,← h,← budget_eq]⟩

theorem upper_blocks_explicit (D : Chain n k) (L : ℕ) (hL : 2 ≤ L) :
    ∃ T : Tree n (Matrix k), ∀ f : Table n, D.Maximal f →
      Exact D.decode T f ∧ (T.cost f : ℝ) ≤ budget L k + 1 := by
  let l := L-2
  have h : l+2 = L := Nat.sub_add_cancel hL
  obtain ⟨T,hT⟩ := (Tuning.tuned l).solver k
  refine ⟨D.lift T,?_⟩
  intro f hf
  obtain ⟨ho,hc⟩ := hT _ hf.legal
  exact ⟨D.lift_correct hf _ ho,by rwa [D.lift_cost,← h,← budget_eq]⟩

def coin (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) : Law Bool where
  E f := s*f true + (1-s)*f false
  integrable _ := True
  const c := ⟨trivial,by ring⟩
  add f g _ _ := ⟨trivial,by ring⟩
  mono f g _ _ h := add_le_add (mul_le_mul_of_nonneg_left (h true) hs)
    (mul_le_mul_of_nonneg_left (h false) (sub_nonneg.mpr hs'))

/-- For expected cost, independently deciding whether to run the exact tree
attains the coefficient s/4 at per-input success probability s. -/
theorem expected_upper_blocks (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ∃ T : (k n : ℕ) → Chain n k → Bool → Tree n (Matrix k),
      (∀ k n (D : Chain n k) (f : Table n), D.Maximal f →
        s ≤ (coin s hs hs').E (success D.decode (T k n D) f)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K,
        ∀ n (D : Chain n k) (f : Table n), D.Maximal f →
          (coin s hs hs').E (fun b => ((T k n D b).cost f : ℝ)) ≤
            (s/4+ε)*(k:ℝ)^2 := by
  classical
  obtain ⟨U,ho,hc⟩ := upper_blocks
  let T := fun k n (D : Chain n k) (b : Bool) =>
    if b then U k n D else Tree.done (fun _ => (∅ : Row k))
  refine ⟨T,?_,?_⟩
  · intro k n D f h
    have h₁ : success D.decode (T k n D) f true = 1 := by
      simp [success,T,ho k n D f h]
    have h₂ : 0 ≤ success D.decode (T k n D) f false := by
      unfold success
      split <;> norm_num
    simp only [coin,h₁,mul_one]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hs') h₂)
  intro ε he
  obtain ⟨K,hK⟩ := hc ε he
  refine ⟨K,?_⟩
  intro k hk n D f h
  simp [coin,T,Tree.cost]
  refine (mul_le_mul_of_nonneg_left (hK k hk n D f h) hs).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right hs' he.le]

end ChainRecovery
