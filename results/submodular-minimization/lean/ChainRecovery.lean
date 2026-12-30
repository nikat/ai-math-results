module

public import ChainRecovery.Costs

/-!
# The sharp leading constant for a supplied maximal chain
-/

@[expose] public section
noncomputable section

open Finset

namespace ChainRecovery

/-- A deterministic strategy for each supplied chain works for every legal
input. Conversely every fixed strict chain imposes the same asymptotic lower
bound, even allowing randomized strategies and arbitrary output types. -/
theorem quarter :
    (∃ T : (k n : ℕ) → Chain n k → Tree n (Matrix k),
      (∀ k n (D : Chain n k) (f : Table n), D.Maximal f → Exact D.decode (T k n D) f) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K,
        ∀ n (D : Chain n k) (f : Table n), D.Maximal f →
          ((T k n D).cost f : ℝ) ≤ (1/4+ε)*(k:ℝ)^2) ∧
    (∀ s ε : ℝ, 0 < s → 0 < ε →
      ∃ K : ℕ, ∀ k ≥ K, ∀ n (D : Chain n k), (∀ i, (D.block i).Nonempty) →
        ∀ {Ω α : Type} (P : Law Ω) (read : α → Row n → Prop)
          (T : Ω → Tree n α) (q : ℕ), D.Reliable P read T q s →
            (1/4-ε)*(k:ℝ)^2 ≤ q) :=
  ⟨upper_blocks,lower_blocks⟩

end ChainRecovery

#print axioms ChainRecovery.quarter
#print axioms ChainRecovery.upper_blocks_known
#print axioms ChainRecovery.upper_blocks_explicit
#print axioms ChainRecovery.Hard.finite_lower
#print axioms ChainRecovery.lower_blocks_explicit
#print axioms ChainRecovery.expected_lower_blocks
#print axioms ChainRecovery.expected_upper_blocks
