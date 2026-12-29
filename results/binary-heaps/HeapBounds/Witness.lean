import HeapBounds.Application
import HeapBounds.CellsBase
import HeapBounds.CellsAdaptive
import HeapBounds.CellsMerges
import HeapBounds.CellsFirst

/-! The remaining price interface uses individual signed retained terms
and a one-unit error for each. The term arrays themselves are checked
by kernel computation. The agreement with the block-level kernels on
all these evaluations is an explicit premise. -/
namespace HeapBounds
open Filter Topology Truncation Pricing TermCheck

structure TermSource (p : Kernels) (t : Tables) : Prop where
  ordinary : Supports cellsBase (baseData p.ordinary t.base).center
  atFive : Supports cellsAdaptive (retained p.firstFive scale5 t.at5 noOmission)
  formations : Supports cellsMerges
    (retained p.g6 (y/128) t.at6 t.guard6 + retained p.g7 (q7/256) t.at7 t.guard7 +
     retained p.g8 (q8/512) t.at8 t.guard8)
  firsts : Supports cellsFirst
    (retained p.j6 (scale6*accept6) t.at6 t.first6 + retained p.j7 scale7 t.at7 t.first7 +
     retained p.j8 scale8 t.at8 t.first8)

theorem TermSource.centers {p t} (h : TermSource p t) : Centers p t := by
  constructor
  · simpa only [Int.cast_ofNat] using h.ordinary.center cellsBase_ok
  · simpa only [Int.cast_neg,Int.cast_ofNat] using h.atFive.center cellsAdaptive_ok
  · simpa only [Int.cast_neg,Int.cast_ofNat] using h.formations.center cellsMerges_ok
  · simpa only [Int.cast_neg,Int.cast_ofNat] using h.firsts.center cellsFirst_ok

/-- The numerical conclusion of the draft with the assumptions still
needed from the implementation. No assumptions about limiting values. -/
theorem from_terms {p : Kernels} {t : Tables} {L : ℕ → Ledger}
    (source : TermSource p t) (runs : Decomposition L p.series) :
    ∃ ρ ∈ Set.Icc (1.518976305912613:ℝ) 1.518976305944523,
      (∃ q : ℕ → Prog, (∀ n, AdmissibleAt n (q n)) ∧
        Tendsto (fun n : ℕ => mean n (q n) / (n:ℝ)) atTop (𝓝 ρ)) ∧
      limsup (fun n : ℕ => optCost n / (n:ℝ)) atTop ≤ ρ ∧
      ρ < 1.51898 ∧ Achievable 1.518977 :=
  adaptive_construction source.centers runs

end HeapBounds

#print axioms HeapBounds.TermSource.centers
#print axioms HeapBounds.from_terms
