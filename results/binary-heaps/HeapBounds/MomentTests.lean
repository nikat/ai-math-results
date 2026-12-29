import HeapBounds.Terminal
import HeapBounds.SerialAll
import HeapBounds.OrdinaryAll

/-! A sufficient certificate with only marginal tables for the long
words. Every ordinary and adaptive row passes its arithmetic test.
The validity of the input moments is a separate hypothesis. -/
namespace HeapBounds
open Filter Topology Truncation Concrete Boundary TermCheck.Payload
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
set_option Elab.async false

namespace Truncation.Concrete.Count.Serial

theorem prices (o : Plain.Valid Plain.table Plain.denominator)
    (a : Valid table denominator) (e : Unique.Short.independent.all Unique.test = true) :
    EndpointPrices := by
  apply Execute.prices_of_checks
  obtain ⟨m,v⟩ := Unique.Short.reduce e
  simp only [Execute.tested,Bool.and_eq_true]
  exact ⟨⟨⟨Plain.ordinary o,adaptive a⟩,m⟩,v⟩

end Truncation.Concrete.Count.Serial

open Truncation.Concrete.Count in
theorem from_moments {L : ℕ → Ledger}
    (o : Serial.Plain.Valid Serial.Plain.table Serial.Plain.denominator)
    (a : Serial.Valid Serial.table Serial.denominator)
    (e : Unique.Short.independent.all Unique.test = true)
    (r : LowerRun L kernels) :
    ∃ ρ ∈ Set.Icc (1.518976305912613:ℝ) 1.518976305944523,
      (∃ q : ℕ → Prog, (∀ n, AdmissibleAt n (q n)) ∧
        Tendsto (fun n : ℕ => mean n (q n) / (n:ℝ)) atTop (𝓝 ρ)) ∧
      limsup (fun n : ℕ => optCost n / (n:ℝ)) atTop ≤ ρ ∧
      ρ < 1.51898 ∧ Achievable 1.518977 :=
  from_boundary Stake.classes (Serial.prices o a e) r

end
end HeapBounds

#print axioms HeapBounds.Truncation.Concrete.Count.Serial.Plain.verified
#print axioms HeapBounds.Truncation.Concrete.Count.Serial.verified
#print axioms HeapBounds.from_moments
