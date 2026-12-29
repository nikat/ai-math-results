import HeapBounds.GridProof
import HeapBounds.ChargeCertificate
import HeapBounds.Synthesis

/-! The two grids controlling the ordinary price and the first change
are compared row by row, including both the word and its integer weight.
The five mass tests and the 1,492 arithmetic brackets are internal.
The semantic identifications and the program instances remain inputs. -/
namespace HeapBounds
open Filter Topology Truncation Routing Sparse Fast TermCheck.Payload
noncomputable section

set_option maxRecDepth 20000
set_option maxHeartbeats 40000000

theorem base_grid : (sparseRun 5 14).Perm baseTable := by
  have e : (arrange (report level5 14)).map Prod.snd = baseTable := by decide +kernel
  exact (table5 14).trans ((arrange_perm _).symm.trans (List.Perm.of_eq e))

theorem adaptive_grid : (sparseRun 5 13).Perm adaptiveTable := by
  have e : (arrange (report level5 13)).map Prod.snd = adaptiveTable := by decide +kernel
  exact (table5 13).trans ((arrange_perm _).symm.trans (List.Perm.of_eq e))

theorem from_prices {p : Kernels} {L : ℕ → Ledger} {r : Reductions p}
    (h : Realizes p r) (run : LowerRun L p) :
    ∃ ρ ∈ Set.Icc (1.518976305912613:ℝ) 1.518976305944523,
      (∃ q : ℕ → Prog, (∀ n, AdmissibleAt n (q n)) ∧
        Tendsto (fun n : ℕ => mean n (q n) / (n:ℝ)) atTop (𝓝 ρ)) ∧
      limsup (fun n : ℕ => optCost n / (n:ℝ)) atTop ≤ ρ ∧
      ρ < 1.51898 ∧ Achievable 1.518977 :=
  from_lower tested (h.calculations base_grid adaptive_grid) run

end
end HeapBounds

#print axioms HeapBounds.base_grid
#print axioms HeapBounds.adaptive_grid
#print axioms HeapBounds.from_prices
