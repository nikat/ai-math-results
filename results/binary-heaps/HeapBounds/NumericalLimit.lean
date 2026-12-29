import HeapBounds.FaceAll
import HeapBounds.EdgeTwenty

/-! The concrete cost sequence has a limit in the claimed interval.
There is no program or population premise in that numerical statement.
Turning it into a statement about heaps still uses a finite run. -/
namespace HeapBounds
open Filter Topology Truncation Concrete Boundary TermCheck.Payload
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option Elab.async false

namespace Truncation.Concrete
open Count

theorem source_prices : Unique.Short.independent.all Unique.test = true :=
  Serial.Edge.priced Serial.Edge.Face.items_ok

theorem endpoints : EndpointPrices :=
  Serial.prices Roll.ordinary_ok Roll.adaptive_ok source_prices

def verified : Calculations kernels :=
  ((concrete_expansions Stake.classes).realizes endpoints.atWords).calculations
    base_grid adaptive_grid

theorem raw_sequence : ∃ r : Raw, r.seq = kernels.series :=
  (verified.source (Routing.Sparse.fromTests Routing.Fast.tested)).centers.raw

theorem numerical_limit :
    ∃ ρ ∈ Set.Icc (1.518976305912613 : ℝ) 1.518976305944523,
      Tendsto kernels.series.sum atTop (𝓝 ρ) := by
  obtain ⟨r,e⟩ := raw_sequence
  rw [← e]
  exact r.enclosure

end Truncation.Concrete

theorem from_run {L : ℕ → Ledger}
    (r : LowerRun L kernels) :
    ∃ ρ ∈ Set.Icc (1.518976305912613:ℝ) 1.518976305944523,
      (∃ q : ℕ → Prog, (∀ n, AdmissibleAt n (q n)) ∧
        Tendsto (fun n : ℕ => mean n (q n) / (n:ℝ)) atTop (𝓝 ρ)) ∧
      limsup (fun n : ℕ => optCost n / (n:ℝ)) atTop ≤ ρ ∧
      ρ < 1.51898 ∧ Achievable 1.518977 :=
  from_lower Routing.Fast.tested verified r

end
end HeapBounds

#print axioms HeapBounds.Truncation.Concrete.endpoints
#print axioms HeapBounds.Truncation.Concrete.verified
#print axioms HeapBounds.Truncation.Concrete.numerical_limit
#print axioms HeapBounds.from_run
