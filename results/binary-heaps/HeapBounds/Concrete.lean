import HeapBounds.PriceLinks
import HeapBounds.Selection
import HeapBounds.TraceCompile

/-!
# The numerical conclusion for the concrete visit costs

All the routing, prefix, truncation and rounding data are fixed. This
file isolates the remaining checks of *unweighted* endpoint values.
The implementation and the distributional updates must use the same
finite-size ledger as the visit prices.
-/
namespace HeapBounds
open Filter Topology Truncation Concrete Concrete.Boundary
open TermCheck.PrefixData TermCheck.Payload
noncomputable section

structure EndpointPrices : Prop where
  ordinary : ∀ e ∈ baseData5, plainCost law63 (Concrete.letters e.word) = e.first.real
  adaptive : ∀ e ∈ adaptiveData5, e.word ≠ [] →
    plainCost (thirtyOne.initial first5 true) (Concrete.letters e.word) = e.first.real ∧
    plainCost (thirtyOne.initial first5 false) (Concrete.letters e.word) = e.control.real
  merges : Calibration charges (g6Lines ++ g7Lines ++ g8Lines) mergesBlocks
  visits : Calibration charges (j6Lines ++ j7Lines ++ j8Lines) firstBlocks

theorem EndpointPrices.atWords (h : EndpointPrices) : PricesAtWords kernels charges where
  empty := no_first_charge.1
  ordinary := by
    intro e he
    have eq := run5.fromLaw_total (k := 5) (F := 51) (by decide) (by norm_num) law63 e.word
    exact eq.trans (h.ordinary e he)
  adaptive := by
    intro e he hn
    have eq (b : Bool) := run5.fromLaw_total (k := 5) (F := finishBound 5)
      (by decide) (by norm_num [finishBound]) (thirtyOne.initial first5 b) e.word
    exact ⟨(eq true).trans (h.adaptive e he hn).1,(eq false).trans (h.adaptive e he hn).2⟩
  merges := h.merges
  first := h.visits

theorem from_boundary {L : ℕ → Ledger}
    (hv : VisitClasses) (prices : EndpointPrices) (run : LowerRun L kernels) :
    ∃ ρ ∈ Set.Icc (1.518976305912613:ℝ) 1.518976305944523,
      (∃ q : ℕ → Prog, (∀ n, AdmissibleAt n (q n)) ∧
        Tendsto (fun n : ℕ => mean n (q n) / (n:ℝ)) atTop (𝓝 ρ)) ∧
      limsup (fun n : ℕ => optCost n / (n:ℝ)) atTop ≤ ρ ∧
      ρ < 1.51898 ∧ Achievable 1.518977 :=
  from_schedules (concrete_expansions hv) prices.atWords run

end
end HeapBounds

#print axioms HeapBounds.EndpointPrices.atWords
#print axioms HeapBounds.from_boundary
