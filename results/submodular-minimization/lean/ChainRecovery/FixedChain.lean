module

public import ChainRecovery.Embedding
public import ChainRecovery.Expected

/-!
# Matching lower bounds for every fixed strict chain
-/

@[expose] public section
noncomputable section

open Finset

namespace ChainRecovery

variable {n : ℕ}

variable {k : ℕ} {Ω α : Type} {D : Chain n k} {P : Law Ω}
    {read : α → Row n → Prop} {T : Ω → Tree n α} {q : ℕ} {s : ℝ}

def Chain.Reliable (D : Chain n k) (P : Law Ω) (read : α → Row n → Prop)
    (T : Ω → Tree n α) (q : ℕ) (s : ℝ) : Prop :=
  ∀ f : Table n, D.Maximal f → f (D.sets 0) = 0 →
    P.integrable (byBudget read T q f) ∧ s ≤ P.E (byBudget read T q f)

open scoped Classical

namespace Chain.Representatives

variable (r : D.Representatives)

theorem zero_on_first {g : Table k} (hg : Ternary g) : r.embed g (D.sets 0) = 0 := by
  have he : D.sets 0 = D.expand ∅ := by simp [expand]
  rw [he,r.embed_expand,hg.2.1]

theorem transfers (h : D.Reliable P read T q s) :
    ChainRecovery.Reliable P (r.translate read) (fun ω => r.simulate (T ω)) q s := by
  intro g hg
  have he : byBudget (r.translate read) (fun ω => r.simulate (T ω)) q g =
      byBudget read T q (r.embed g) := by
    funext ω
    simp only [byBudget,r.simulate_exact read (T ω) hg.1,r.simulate_cost]
  rw [he]
  exact h _ (r.embed_maximal hg.1) (r.zero_on_first hg)

theorem transfers_success (g : Table k) (hg : Legal g) :
    success (r.translate read) (fun ω => r.simulate (T ω)) g =
    success read T (r.embed g) := by
  funext ω
  simp only [success,r.simulate_exact read (T ω) hg]

theorem transfers_cost (g : Table k) :
    (fun ω => ((r.simulate (T ω)).cost g : ℝ)) =
    (fun ω => ((T ω).cost (r.embed g) : ℝ)) := by
  funext ω
  rw [r.simulate_cost]

end Chain.Representatives

theorem lower_blocks_explicit (hD : ∀ i, (D.block i).Nonempty)
    (h : D.Reliable P read T q s) (hs : 0 < s) :
    (pairs k:ℝ) - 1 - 2*Real.sqrt ((pairs k:ℝ)*(k+1)*(-Real.log s)) ≤ q :=
  lower_explicit ((D.representatives hD).transfers h) hs

/-- The threshold is independent of the prescribed chain, all block sizes,
the ambient dimension, the algorithm and the decoder. -/
theorem lower_blocks (s ε : ℝ) (hs : 0 < s) (he : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ n (D : Chain n k), (∀ i, (D.block i).Nonempty) →
      ∀ {Ω α : Type} (P : Law Ω) (read : α → Row n → Prop)
        (T : Ω → Tree n α) (q : ℕ), D.Reliable P read T q s →
          (1/4-ε)*(k:ℝ)^2 ≤ q := by
  obtain ⟨K,hK⟩ := lower s ε hs he
  refine ⟨K,?_⟩
  intro k hk n D hD Ω α P read T q h
  exact hK k hk P _ _ q ((D.representatives hD).transfers h)

/-- The same embedded instance works against every randomized solver. -/
theorem expected_lower_blocks (D : Chain n k) (hD : ∀ i, (D.block i).Nonempty) :
    ∃ f : Table n, D.Maximal f ∧ f (D.sets 0) = 0 ∧ ∀ {Ω α : Type} (P : Law Ω)
      (read : α → Row n → Prop) (T : Ω → Tree n α) (s : ℝ),
      (∀ g : Table n, D.Maximal g → g (D.sets 0) = 0 →
        P.integrable (success read T g) ∧ s ≤ P.E (success read T g)) →
      (∀ g : Table n, D.Maximal g → g (D.sets 0) = 0 → P.integrable (fun ω => ((T ω).cost g : ℝ))) →
      s*((pairs k:ℝ)+1)-1 ≤ P.E (fun ω => ((T ω).cost f : ℝ)) := by
  let r := D.representatives hD
  let g₀ := Hard.table (Hard.bottom k) ∅
  refine ⟨r.embed g₀,r.embed_maximal (Hard.legal (Hard.empty_matching _)),
    r.zero_on_first (Hard.ternary (Hard.empty_matching _)),?_⟩
  intro Ω α P read T s h hc
  rw [← r.transfers_cost g₀]
  refine expected_lower P (r.translate read) (fun ω => r.simulate (T ω)) s ?_ ?_
  · intro g hg
    rw [r.transfers_success g hg.1]
    exact h _ (r.embed_maximal hg.1) (r.zero_on_first hg)
  intro g hg
  rw [r.transfers_cost g]
  exact hc _ (r.embed_maximal hg.1) (r.zero_on_first hg)

end ChainRecovery
