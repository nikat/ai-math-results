import HeapBounds.Plans

/-!
# Exact obligations for the numerical theorem

The five routing checks, the six signed reductions with their variation
bounds and the site-by-site integer matches are separated from the
finite-height implementation obligations in Decomposition.
-/
namespace HeapBounds
open Truncation Routing Sparse Pricing TermCheck Filter Topology

structure Calculations (p : Kernels) where
  g6 : Plan p.g6 (y/128) 5891436697810
  g7 : Plan p.g7 (q7/256) 598146373070
  g8 : Plan p.g8 (q8/512) 1712647772979
  j6 : Plan p.j6 (scale6*accept6) 1410958453623
  j7 : Plan p.j7 scale7 415861237657
  j8 : Plan p.j8 scale8 406419264455
  empty : p.firstFive.after.total [] = p.firstFive.before.total []
  base : Matches cellsBase (baseAtoms p.ordinary)
  atFive : Matches cellsAdaptive (fiveAtoms p.firstFive)
  guards : Matches cellsMerges ((g6.entries ++ g7.entries) ++ g8.entries)
  visits : Matches cellsFirst ((j6.entries ++ j7.entries) ++ j8.entries)

noncomputable def Calculations.tables {p : Kernels} (c : Calculations p) (t : Tallies) :
    Tables :=
  ⟨t.base,t.at5,t.at6,t.at7,t.at8,c.g6.omission,c.g7.omission,c.g8.omission,
   c.j6.omission,c.j7.omission,c.j8.omission⟩

theorem Calculations.source {p : Kernels} (c : Calculations p) (t : Tallies) :
    TermSource p (c.tables t) := by
  refine ⟨TermCheck.ordinary (p := p) _ c.base,
    TermCheck.firstFive (p := p) _ c.empty c.atFive, ?_, ?_⟩
  · have h := c.guards.supports
    rw [List.sum_append,List.sum_append,c.g6.total t.at6,c.g7.total t.at7,c.g8.total t.at8] at h
    exact h
  · have h := c.visits.supports
    rw [List.sum_append,List.sum_append,c.j6.total t.at6,c.j7.total t.at7,c.j8.total t.at8] at h
    exact h

/-- A conditional form of Theorem 2. In particular the existence of
the finite-height comparison programs is part of the input. -/
theorem from_entries {p : Kernels} {L : ℕ → Ledger}
    (tested : allTests = true) (c : Calculations p) (runs : Decomposition L p.series) :
    ∃ ρ ∈ Set.Icc (1.518976305912613:ℝ) 1.518976305944523,
      (∃ q : ℕ → Prog, (∀ n, AdmissibleAt n (q n)) ∧
        Tendsto (fun n : ℕ => mean n (q n) / (n:ℝ)) atTop (𝓝 ρ)) ∧
      limsup (fun n : ℕ => optCost n / (n:ℝ)) atTop ≤ ρ ∧
      ρ < 1.51898 ∧ Achievable 1.518977 :=
  from_terms (c.source (fromTests tested)) runs

end HeapBounds

#print axioms HeapBounds.Calculations.source
#print axioms HeapBounds.from_entries
