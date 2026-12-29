import HeapBounds.Mixed
import HeapBounds.EdgeDerived
import HeapBounds.ReduceRegular
import HeapBounds.OpenReduced

/-! All price checks can be supplied by proving 20 ordinary, 18 paired
adaptive and 50 single-source terminal rows. The arithmetic certificates
for the omitted words are part of the implication. -/
namespace HeapBounds
open Filter Topology Truncation Concrete Boundary TermCheck.Payload
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
set_option Elab.async false

namespace Truncation.Concrete.Count.Terminal
open Execute

def checks := Reduce.Short.ordinary && Adaptive.Open.rows.all Execute.change &&
  Unique.Short.independent.all Unique.test

theorem counts : Reduce.Short.ordinaryRows.length = 20 ∧ Adaptive.Open.rows.length = 18 ∧
    Unique.Short.independent.length = 50 :=
  ⟨Reduce.Short.row_counts.1,Adaptive.Open.count,Unique.Short.counts_free.1⟩

theorem iff_checks : Execute.tested = true ↔ checks = true := by
  unfold Execute.tested checks
  simp only [Bool.and_eq_true]
  rw [Reduce.Short.base_iff Erase.one (Reduce.Short.twice Erase.one),
    Adaptive.Open.reduced Erase.one]
  constructor
  · rintro ⟨⟨h,m⟩,v⟩
    refine ⟨h,List.all_eq_true.mpr ?_⟩
    intro e he
    unfold Unique.Short.independent at he
    obtain ⟨hb,hf⟩ := List.mem_filter.mp he
    unfold Unique.Short.base at hb
    obtain ⟨hx,_⟩ := List.mem_filter.mp hb
    have hr : e ∈ Unique.rows := by
      rw [Unique.Short.full,List.mem_cons,List.mem_cons] at hx
      have hn : e.source ≠ .safe := (of_decide_eq_true hf).2
      rcases hx with rfl|rfl|hx
      · exact False.elim (hn rfl)
      · exact False.elim (hn rfl)
      · exact hx
    exact List.all_eq_true.mp (Unique.two.mpr ⟨m,v⟩) e (List.mem_filter.mp hr).1
  · rintro ⟨h,p⟩
    obtain ⟨m,v⟩ := Unique.Short.reduce p
    exact ⟨⟨h,m⟩,v⟩

theorem prices (h : checks = true) : EndpointPrices :=
  prices_of_checks (iff_checks.mpr h)

end Truncation.Concrete.Count.Terminal

theorem from_short {L : ℕ → Ledger} (h : Count.Terminal.checks = true)
    (r : LowerRun L kernels) :
    ∃ ρ ∈ Set.Icc (1.518976305912613:ℝ) 1.518976305944523,
      (∃ q : ℕ → Prog, (∀ n, AdmissibleAt n (q n)) ∧
        Tendsto (fun n : ℕ => mean n (q n) / (n:ℝ)) atTop (𝓝 ρ)) ∧
      limsup (fun n : ℕ => optCost n / (n:ℝ)) atTop ≤ ρ ∧
      ρ < 1.51898 ∧ Achievable 1.518977 :=
  from_boundary Stake.classes (Count.Terminal.prices h) r

end
end HeapBounds

#print axioms HeapBounds.Truncation.Concrete.Count.Terminal.iff_checks
#print axioms HeapBounds.from_short
