import HeapBounds.Raw
import HeapBounds.Regroup
import HeapBounds.Replacement

/-! Connect the finite comparison model to the error calculation. No
limiting frequencies, cost limits, or interval for a limiting coefficient
are hypotheses of the resulting implication. -/
namespace HeapBounds
open Filter Topology Pricing Regroup Inventory Truncation
noncomputable section

/-- Fixed-height verification obligations, with k in levels. Upper merges
are priced on the history after the adaptive layers. -/
structure Run (k : ℕ) where
  tree : Tree
  prog : Prog
  perfect : Perfect k tree
  fits : Fits tree.keys.length tree
  output : Good tree.keys.length tree prog
  chain : Chain (Ranks tree.keys.length)
  layers : chain.Checks (rankWeight tree.keys.length k)
  FinalHistory : Type
  observed : Ranks tree.keys.length → FinalHistory
  tail : RV (Ranks tree.keys.length)
  counted : ∀ σ, rankCost tree.keys.length prog σ = chain.paid σ + tail σ
  ordinary : Cond (rankWeight tree.keys.length k) observed tail (chain.upper + total chain.p8)

def Run.ledger {k : ℕ} (r : Run k) : Ledger :=
  r.chain.ledger (rankWeight r.tree.keys.length k)

theorem Run.valid {k : ℕ} (r : Run k) : r.ledger.valid k :=
  Chain.valid_of_run r.perfect r.fits r.output r.layers r.observed r.tail r.counted r.ordinary

/-- A finite-height decomposition. The finite comparison program has k
levels. The idealized populations are priced at edge height k-1. -/
structure Decomposition (L : ℕ → Ledger) (s : Sequences) where
  runs : ∀ k ≥ 9, ∃ r : Run k, r.ledger = L k
  pools : Pools
  rules : Rules pools
  ordinary : Mix (fun k => (L k).base) s.ordinary (fun _ _ => 1) 1
  firstFive : Mix (fun k => (L k).a5) s.firstFive (fun _ _ => 1) 1
  g6 : Mix (fun k => (L k).g6) s.g6 pools.take6 y
  g7 : Mix (fun k => (L k).g7) s.g7 pools.take7 q7
  g8 : Mix (fun k => (L k).g8) s.g8 pools.take8 q8
  j6 : Mix (fun k => (L k).a6) s.j6 pools.pool5 v
  j7 : Mix (fun k => (L k).a7) s.j7 pools.pool6 w6
  j8 : Mix (fun k => (L k).a8) s.j8 pools.pool7 w7

theorem Decomposition.laws {L b a p} {e : Evidence b a p}
    (d : Decomposition L e.seq) : LocalLaws L p b a := by
  obtain ⟨s,t,u,v,w,z⟩ := d.rules.forecasts
  refine ⟨?_, d.ordinary.limit (.const 1) e.ordinary.limit,
    d.firstFive.limit (.const 1) e.firstFive.limit,
    d.g6.limit s e.g6.limit, d.g7.limit t e.g7.limit, d.g8.limit u e.g8.limit,
    d.j6.limit v e.j6.limit, d.j7.limit w e.j7.limit, d.j8.limit z e.j8.limit⟩
  filter_upwards [eventually_ge_atTop 9] with k hk
  obtain ⟨r,he⟩ := d.runs k hk
  rw [← he]
  exact r.valid

theorem finite_application {L : ℕ → Ledger} (r : Raw) (d : Decomposition L r.seq) :
    ∃ c ∈ Set.Icc (1.518976305912613:ℝ) 1.518976305944523,
      Tendsto (fun k => (L k).f8) atTop (𝓝 c) ∧
      limsup (fun n : ℕ => optCost n / (n : ℝ)) atTop ≤ c ∧
      Achievable 1.518977 := by
  obtain ⟨b,a,p,e,eq⟩ := r.complete
  rw [← eq] at d
  exact certified_application (Decomposition.laws (e := e) d) e.rows

end
end HeapBounds

#print axioms HeapBounds.Decomposition.laws
#print axioms HeapBounds.finite_application
