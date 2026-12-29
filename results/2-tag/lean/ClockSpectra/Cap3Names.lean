import ClockSpectra.Cap3CoverProof
/-! Finite shortlist and a choice of names by production lengths. -/
namespace ClockSpectra.Decision.Cap3
open Profile Pump
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem names : representatives.all (fun t => (solve (table t)).isSome) = true := by
  decide +kernel

theorem name_failure {P : Rules} (h : solve P = none)
    (ht : raw P ∈ representatives) : False := by
  have he := List.all_eq_true.mp names _ ht
  change (solve (table (raw P))).isSome = true at he
  rw [raw_spec,h] at he
  contradiction

def relabel (t : Letter × Letter) (k : Letter) :=
  transpose t.1 2 (transpose t.2 1 k)

theorem normalized_size (P : Rules) (t : Letter × Letter) (k : Letter) :
    (NonErase.normalize P t k).length = (P (relabel t k)).length := by
  simp [NonErase.normalize,exchange,relabel]

theorem two_labels (i j : Letter) (ne : i ≠ j) :
    ∃ t ∈ NonErase.axes, relabel t 0 = i ∧ relabel t 1 = j :=
  (by decide : ∀ a b : Letter, a ≠ b →
    ∃ t ∈ NonErase.axes, relabel t 0 = a ∧ relabel t 1 = b) i j ne

end ClockSpectra.Decision.Cap3
