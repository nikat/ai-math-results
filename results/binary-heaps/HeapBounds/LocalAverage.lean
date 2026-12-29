import HeapBounds.LowerQuota

/-! Lifting a fixed-set conditional identity to arbitrarily many keys. -/
namespace HeapBounds.Inventory.Lower
open Finset
noncomputable section

/-- The weight may read every label outside the selected set and a
summary of the ranks within. No independence between them is assumed. -/
theorem local_average {α : Type} {m n : ℕ} (e : Fin m ↪ Fin n)
    (summary : Ranks m → α) (f : Ranks m → ℝ)
    (balance : ∀ W : Ranks m → ℝ, (∀ x y, summary x = summary y → W x = W y) →
      ∑ τ, f τ * W τ = 0)
    (w : Ranks n → ℝ)
    (stable : ∀ s t : Ranks n, (∀ i, i ∉ Set.range e → s i = t i) →
      summary (compress e s) = summary (compress e t) → w s = w t) :
    ∑ s, f (compress e s) * w s = 0 := by
  classical
  let a := Equiv.ofInjective e e.injective
  let extend : Ranks m → Ranks n := fun π => π.extendDomain a
  have fixed (π : Ranks m) (i : Fin n) (hi : i ∉ Set.range e) : extend π i = i :=
    Equiv.Perm.extendDomain_apply_not_subtype π a hi
  have act (π : Ranks m) (i : Fin m) : extend π (e i) = e (π i) :=
    Equiv.Perm.extendDomain_apply_image π a i
  let F := fun s => f (compress e s) * w s
  have row (s : Ranks n) : (∑ π : Ranks m, F (s * extend π)) = 0 := by
    let q := Equiv.mulLeft (compress e s)
    let put (τ : Ranks m) := s * extend (q.symm τ)
    have restrict (τ : Ranks m) : compress e (put τ) = τ := by
      have eq (π : Ranks m) : compress e (s * extend π) = q π := by
        apply compress_unique
        intro i j
        change (compress e s * π) i ≤ (compress e s * π) j ↔ _
        simp only [Equiv.Perm.mul_apply,act,compress_le]
      exact (eq (q.symm τ)).trans (q.apply_symm_apply τ)
    have hw : ∀ x y, summary x = summary y → w (put x) = w (put y) := by
      intro x y h
      apply stable
      · intro i hi
        simp only [put,Equiv.Perm.mul_apply,fixed _ i hi]
      · rwa [restrict,restrict]
    have h := balance (fun τ => w (put τ)) hw
    rw [← Equiv.sum_comp q (fun τ => f τ * w (put τ))] at h
    refine Eq.trans (sum_congr rfl ?_) h
    intro π _
    have hit : put (q π) = s * extend π := by simp [put]
    rw [← hit]
    exact congrArg (fun z => f z * w (put (q π))) (restrict (q π))
  have double := sum_congr (s₁ := univ) rfl (fun σ _ => row σ)
  have col (π : Ranks m) : (∑ σ : Ranks n, F (σ * extend π)) = ∑ σ, F σ :=
    Equiv.sum_comp (Equiv.mulRight (extend π)) F
  rw [sum_comm] at double
  simp only [col,sum_const,card_univ,nsmul_eq_mul,mul_zero] at double
  have hp : (0 : ℝ) < Fintype.card (Ranks m) := by exact_mod_cast Fintype.card_pos
  exact (mul_eq_zero.mp double).resolve_left hp.ne'


end
end HeapBounds.Inventory.Lower
#print axioms HeapBounds.Inventory.Lower.local_average
