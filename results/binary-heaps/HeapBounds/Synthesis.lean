import HeapBounds.Supply
import HeapBounds.ExtraCharge
import HeapBounds.Entries

/-!
# Inserting the lower computation into the numerical theorem

The base accounting below requires a price representation only for
navigation and visits after formation. The 63-key term is supplied
by the forecast of the matched inventories and a finite update.
The conversion does not construct the comparison programs.
-/
namespace HeapBounds
open Filter Topology Pricing Inventory Truncation Routing Sparse
open Inventory.Lower.ThirtyOne
noncomputable section

def continuation (p : Kernels) (k : ℕ) :=
  fixed k + iter 5 p.ordinary.total (k-5) [] / 64

structure LowerRun (L : ℕ → Ledger) (p : Kernels) where
  runs : ∀ k ≥ 9, ∃ r : Run k, r.ledger = L k
  pools : Pools
  steps : Score.Steps pools
  charge : Count
  formation : Score.Adjusted charge predicted63
  rest : Mix (fun k => (L k).base - avg (charge k) / 64) (continuation p)
    (fun _ _ => 1) 1
  firstFive : Mix (fun k => (L k).a5) p.series.firstFive (fun _ _ => 1) 1
  g6 : Mix (fun k => (L k).g6) p.series.g6 pools.take6 y
  g7 : Mix (fun k => (L k).g7) p.series.g7 pools.take7 q7
  g8 : Mix (fun k => (L k).g8) p.series.g8 pools.take8 q8
  j6 : Mix (fun k => (L k).a6) p.series.j6 pools.pool5 v
  j7 : Mix (fun k => (L k).a7) p.series.j7 pools.pool6 w6
  j8 : Mix (fun k => (L k).a8) p.series.j8 pools.pool7 w7

def LowerRun.ordinary {L p} (r : LowerRun L p) :
    Mix (fun k => (L k).base) p.series.ordinary (fun _ _ => 1) 1 := by
  have m := r.rest.withCharge (r.formation.forecast forecast63) (1/64)
  have ha : (fun k => (L k).base - avg (r.charge k) / 64 + avg (r.charge k) * (1/64)) =
      (fun k => (L k).base) := by funext k; ring
  have hb : (fun k => continuation p k + b63 * (1/64)) = p.series.ordinary := by
    funext k
    change continuation p k + b63 * (1/64) = baseSeq p.ordinary k
    unfold continuation baseSeq
    ring
  rw [ha,hb] at m
  exact m

def LowerRun.decomposition {L p} (r : LowerRun L p) : Decomposition L p.series :=
  ⟨r.runs,r.pools,r.steps.rules,r.ordinary,r.firstFive,r.g6,r.g7,r.g8,r.j6,r.j7,r.j8⟩

theorem from_lower {p : Kernels} {L : ℕ → Ledger}
    (tested : allTests = true) (c : Calculations p) (r : LowerRun L p) :
    ∃ ρ ∈ Set.Icc (1.518976305912613:ℝ) 1.518976305944523,
      (∃ q : ℕ → Prog, (∀ n, AdmissibleAt n (q n)) ∧
        Tendsto (fun n : ℕ => mean n (q n) / (n:ℝ)) atTop (𝓝 ρ)) ∧
      limsup (fun n : ℕ => optCost n / (n:ℝ)) atTop ≤ ρ ∧
      ρ < 1.51898 ∧ Achievable 1.518977 :=
  from_entries tested c r.decomposition

end
end HeapBounds

#print axioms HeapBounds.LowerRun.decomposition
#print axioms HeapBounds.from_lower

