import HeapBounds.MomentTests
import HeapBounds.RollMatch
import HeapBounds.RollComplete

/-! Discharge both long-word certificates from the measured populations. -/
namespace HeapBounds
open Filter Topology Truncation Concrete Boundary TermCheck.Payload
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
set_option Elab.async false

namespace Truncation.Concrete.Count.Roll

theorem start_ok : Recover.Start := by
  intro g z
  simpa only [First.scale0, Int.cast_one, one_mul] using First.age0 g z

theorem ordinary_ok :
    Serial.Plain.Valid Serial.Plain.table Serial.Plain.denominator :=
  Recover.plain established start_ok

theorem adaptive_ok : Serial.Valid Serial.table Serial.denominator :=
  Recover.adaptive established start_ok

end Truncation.Concrete.Count.Roll

open Truncation.Concrete.Count in
theorem from_sources {L : ℕ → Ledger}
    (e : Unique.Short.independent.all Unique.test = true)
    (r : LowerRun L kernels) :
    ∃ ρ ∈ Set.Icc (1.518976305912613:ℝ) 1.518976305944523,
      (∃ q : ℕ → Prog, (∀ n, AdmissibleAt n (q n)) ∧
        Tendsto (fun n : ℕ => mean n (q n) / (n:ℝ)) atTop (𝓝 ρ)) ∧
      limsup (fun n : ℕ => optCost n / (n:ℝ)) atTop ≤ ρ ∧
      ρ < 1.51898 ∧ Achievable 1.518977 :=
  from_moments Roll.ordinary_ok Roll.adaptive_ok e r

end
end HeapBounds

#print axioms HeapBounds.Truncation.Concrete.Count.Roll.ordinary_ok
#print axioms HeapBounds.Truncation.Concrete.Count.Roll.adaptive_ok
#print axioms HeapBounds.from_sources
