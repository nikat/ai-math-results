import HeapBounds.PrefixTables
import HeapBounds.GridJoin

/-! The six expansions use the previously checked exact grid reports.
The price book only needs to match unweighted endpoint prices.
The discarded budgets, retained words, signed multipliers, and
upfront charges require no hypotheses in this reduction. -/
namespace HeapBounds.TermCheck.PrefixData
open Filter Topology Payload Truncation Routing Sparse Fast Pricing
noncomputable section

theorem three {p₆ : Switch 6 s} {p₇ : Switch 7 s} {p₈ : Switch 8 s}
    {a₆ a₇ a₈ c₆ c₇ c₈ : ℝ}
    {b : Book} {u v t : List Line} {data : List Block}
    (h₆ : Expansion p₆ a₆ level6 (roots u) (items u b))
    (h₇ : Expansion p₇ a₇ level7 (roots v) (items v b))
    (h₈ : Expansion p₈ a₈ level8 (roots t) (items t b))
    (d₆ : limit (items u b) ≤ c₆/10^28)
    (d₇ : limit (items v b) ≤ c₇/10^28)
    (d₈ : limit (items t b) ≤ c₈/10^28)
    (ht : exactList (tickets (u++v++t)) data = true)
    (hb : Calibration b (u++v++t) data) :
    (labels (compile h₆ (table6 13) d₆) ++ labels (compile h₇ (table7 13) d₇) ++
      labels (compile h₈ (table8 13) d₈)).Perm (data.flatMap Block.labels) := by
  have e := checked ht hb
  simp only [tickets,List.flatMap_append,trim,List.filter_append] at e
  exact (((label_equiv h₆ (table6 13) d₆).append
    (label_equiv h₇ (table7 13) d₇)).append
    (label_equiv h₈ (table8 13) d₈)).trans (.of_eq e)

structure Expansions (p : Kernels) (b : Book) : Prop where
  g6 : Expansion p.g6 (y/128) level6 (roots g6Lines) (items g6Lines b)
  g7 : Expansion p.g7 (q7/256) level7 (roots g7Lines) (items g7Lines b)
  g8 : Expansion p.g8 (q8/512) level8 (roots g8Lines) (items g8Lines b)
  j6 : Expansion p.j6 (scale6*accept6) level6 (roots j6Lines) (items j6Lines b)
  j7 : Expansion p.j7 scale7 level7 (roots j7Lines) (items j7Lines b)
  j8 : Expansion p.j8 scale8 level8 (roots j8Lines) (items j8Lines b)

structure PricesAtWords (p : Kernels) (b : Book) : Prop where
  empty : p.firstFive.after.total [] = p.firstFive.before.total []
  ordinary : ∀ e ∈ baseData5, p.ordinary.total e.word = e.first.real
  adaptive : ∀ e ∈ adaptiveData5, e.word ≠ [] →
    p.firstFive.after.total e.word = e.first.real ∧
    p.firstFive.before.total e.word = e.control.real
  merges : Calibration b (g6Lines ++ g7Lines ++ g8Lines) mergesBlocks
  first : Calibration b (j6Lines ++ j7Lines ++ j8Lines) firstBlocks

def Expansions.reductions {p : Kernels} {b : Book} (e : Expansions p b) : Reductions p where
  g6 := compile e.g6 (table6 13) (g6_budget b)
  g7 := compile e.g7 (table7 13) (g7_budget b)
  g8 := compile e.g8 (table8 13) (g8_budget b)
  j6 := compile e.j6 (table6 13) (j6_budget b)
  j7 := compile e.j7 (table7 13) (j7_budget b)
  j8 := compile e.j8 (table8 13) (j8_budget b)

theorem Expansions.realizes {p : Kernels} {b : Book} (e : Expansions p b)
    (h : PricesAtWords p b) : Realizes p e.reductions where
  empty := h.empty
  ordinary := h.ordinary
  adaptive := h.adaptive
  merges := three e.g6 e.g7 e.g8 (g6_budget b) (g7_budget b) (g8_budget b)
    merges_exact h.merges
  visits := three e.j6 e.j7 e.j8 (j6_budget b) (j7_budget b) (j8_budget b)
    first_exact h.first

theorem from_schedules {p : Kernels} {L : ℕ → Ledger} {b : Book}
    (e : Expansions p b) (h : PricesAtWords p b) (run : LowerRun L p) :
    ∃ ρ ∈ Set.Icc (1.518976305912613:ℝ) 1.518976305944523,
      (∃ q : ℕ → Prog, (∀ n, AdmissibleAt n (q n)) ∧
        Tendsto (fun n : ℕ => mean n (q n) / (n:ℝ)) atTop (𝓝 ρ)) ∧
      limsup (fun n : ℕ => optCost n / (n:ℝ)) atTop ≤ ρ ∧
      ρ < 1.51898 ∧ Achievable 1.518977 :=
  from_prices (e.realizes h) run

end
end HeapBounds.TermCheck.PrefixData
#print axioms HeapBounds.TermCheck.PrefixData.Expansions.realizes
#print axioms HeapBounds.TermCheck.PrefixData.from_schedules
