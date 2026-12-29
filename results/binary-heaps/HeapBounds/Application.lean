import HeapBounds.Kernels
import HeapBounds.Passage
import HeapBounds.Spine

/-! The all-size application. The instance of the two local structures and
the finite centre checks for the reference builder remain proof obligations.
This is a conditional theorem and does not assert that these inputs exist. -/
namespace HeapBounds
open Filter Topology Truncation

/-- From fixed-height calculations to the statement of Theorem 2.
The programs witnessing the limit are chosen independently of epsilon. -/
theorem adaptive_construction {p : Kernels} {t : Tables} {L : ℕ → Ledger}
    (h : Centers p t) (d : Decomposition L p.series) :
    ∃ ρ ∈ Set.Icc (1.518976305912613:ℝ) 1.518976305944523,
      (∃ q : ℕ → Prog, (∀ n, AdmissibleAt n (q n)) ∧
        Tendsto (fun n : ℕ => mean n (q n) / (n:ℝ)) atTop (𝓝 ρ)) ∧
      limsup (fun n : ℕ => optCost n / (n:ℝ)) atTop ≤ ρ ∧
      ρ < 1.51898 ∧ Achievable 1.518977 := by
  obtain ⟨r,hr⟩ := h.raw
  rw [← hr] at d
  obtain ⟨ρ,numeric,conv,up,slope⟩ := finite_application r d
  refine ⟨ρ,numeric,all_sizes conv ?_,up,numeric.2.trans_lt (by norm_num),slope⟩
  filter_upwards [eventually_ge_atTop 9] with k hk
  obtain ⟨a,e⟩ := d.runs k hk
  rw [← e]
  exact a.valid.2.2.2.2

end HeapBounds

#print axioms HeapBounds.adaptive_construction
