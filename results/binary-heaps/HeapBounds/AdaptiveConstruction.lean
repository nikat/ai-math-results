import HeapBounds.PairingLimit

/-! Theorem 2. The order of the finite alphabets is fixed once for
the allocation tables. The witness is a family of admissible
comparison trees, one for every input size. -/
namespace HeapBounds
open Filter Topology Truncation Concrete
open Inventory Inventory.Lower.Sorting Inventory.Pairing
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option Elab.async false

@[instance_reducible] private def byIndex (α : Type) [Fintype α] : LinearOrder α :=
  LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective

/-- The coefficient is the exact sum specified by
`Truncation.Concrete.series_value`. The interval bounds this construction. -/
theorem adaptive_coefficient :
    coefficient ∈ Set.Icc (1.518976305912613:ℝ) 1.518976305944523 ∧
    (∃ q : ℕ → Prog, (∀ n, AdmissibleAt n (q n)) ∧
      Tendsto (fun n : ℕ => mean n (q n) / (n:ℝ)) atTop (𝓝 coefficient)) ∧
    limsup (fun n : ℕ => optCost n / (n:ℝ)) atTop ≤ coefficient ∧
    coefficient < 1.51898 ∧ Achievable 1.518977 :=
  ⟨coefficient_limit.2,
    @ConcreteRun.realized (@byIndex State alphabet) (@byIndex layer5.S Routed.states)
      (@byIndex layer6.S s6) (@byIndex layer7.S s7)⟩

/-- Unconditional form of the conclusion of `from_lower`. -/
theorem adaptive_heaps :
    ∃ ρ ∈ Set.Icc (1.518976305912613:ℝ) 1.518976305944523,
      (∃ q : ℕ → Prog, (∀ n, AdmissibleAt n (q n)) ∧
        Tendsto (fun n : ℕ => mean n (q n) / (n:ℝ)) atTop (𝓝 ρ)) ∧
      limsup (fun n : ℕ => optCost n / (n:ℝ)) atTop ≤ ρ ∧
      ρ < 1.51898 ∧ Achievable 1.518977 :=
  ⟨coefficient,adaptive_coefficient⟩

end
end HeapBounds

#print axioms HeapBounds.adaptive_coefficient
#print axioms HeapBounds.adaptive_heaps
