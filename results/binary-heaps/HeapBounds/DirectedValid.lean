import HeapBounds.DirectedBasic
import HeapBounds.DirectedTail

namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge.Directed
open Boundary TermCheck.PrefixData
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

theorem den_eq : (den table : ℝ) = mass := by
  simpa only [den,Serial.value,one_mul,Dist.const,mul_one] using
    table_ok .unit .unit right_unit rest_unit

private theorem read_ok (k : ℕ) (hk : k ≤ 2) :
    (table 0 0 (hTag k) .unit : ℝ) = den table *
    (projected .directed).eval (fun t => read k t.1) := by
  have e : check .right (hTag k) = true ∧ check .rest (hTag k) = true := by
    rcases k with _|(_|(_|k))
    · exact ⟨right_h0,rest_h0⟩
    · exact ⟨right_h1,rest_h1⟩
    · exact ⟨right_h2,rest_h2⟩
    · omega
  rw [table_ok _ _ e.1 e.2,hTag_eq hk,den_eq]
  simp only [Serial.value,mul_one]

theorem valid : Valid .directed table := by
  change Simple table (projected .directed)
  refine ⟨read_ok,?_,?_⟩
  · rw [table_ok _ _ right_t0 rest_t0,den_eq]
    simp only [Serial.value,mul_one]
  · rw [table_ok _ _ right_unit rest_unit,den_eq]
    simp only [Serial.value,one_mul]

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge.Directed

#print axioms HeapBounds.Truncation.Concrete.Count.Serial.Edge.Directed.valid
