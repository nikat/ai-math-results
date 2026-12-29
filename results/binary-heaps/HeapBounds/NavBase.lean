import HeapBounds.NavFrontier
import HeapBounds.Relabel

/-! The labelled frontier used in the program has exactly the
two empirically measured 63-key prices. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Truncation.Routing
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest


open Inventory Inventory.Pairing

open Inventory.Lower.Sorting Inventory.Lower.Sorting.Parents
open Realization Boundary
open HeldVisit.Physical (Out63 pass63 after63 Priced)
set_option linter.concreteInstances false

namespace Wake

open HeldVisit.Physical (raw63 marks63 original63 reserved63 base63 first63
  base63_price first63_price launch63)
open HeldSites.Calendar
local instance : Fintype Lower.Sorting.State := alphabet
variable [LinearOrder Lower.Sorting.State]


theorem first_price {k : ℕ} (s : Sample k) :
    firstPrice k (marks63 s) / (2:ℝ)^k = original63 s + reserved63 s := by
  simp only [firstPrice,marks63,Task.marks,HeldVisit.Physical.jobs63,List.map_ofFn,
    HeldVisit.Physical.sum_table,Function.comp_apply,charge5,sum_add_distrib,add_div]
  rfl

omit [LinearOrder Lower.Sorting.State] in
theorem avg_divisor {k : ℕ} (f : Sample k → ℝ) (c : ℝ) :
    Inventory.avg f / c = Inventory.avg (fun s => f s / c) := by
  simp only [Inventory.avg,div_eq_mul_inv,← Finset.sum_mul]
  ring

theorem first_avg (k : ℕ) :
    Inventory.avg (fun s : Sample k => firstPrice k (marks63 s)) / (2:ℝ)^k + fixed (k-1) =
      base63 k + first63 k := by
  rw [avg_divisor,base63_price,first63_price]
  simp only [first_price,Inventory.avg_add]
  ring

omit [LinearOrder Lower.Sorting.State] in
theorem certify {n k : ℕ} (p : Prog) (ok : ∀ s : Ranks n, (target k n).correct s p) :
    ∃ z : Tree, Perfect k z ∧ Fits n z ∧ Good n z p ∧ z.keys.length = n := by
  let a := p.run (value (1 : Ranks n))
  obtain ⟨⟨h,m,_⟩,_⟩ := ok 1
  change a.keys.Perm (List.range n) at m
  refine ⟨a,h,⟨m.nodup_iff.mpr List.nodup_range,fun i hi =>
    List.mem_range.mp (m.mem_iff.mp hi)⟩,?_,m.length_eq.trans List.length_range⟩
  intro σ
  obtain ⟨⟨r,v,u⟩,b⟩ := ok σ
  exact ⟨r.same_shape h,v.trans m.symm,u,p.uses_mono _ _ _ b (fun _ hi => m.mem_iff.mpr hi)⟩

#print axioms first_avg
#print axioms certify
end Wake
end
end HeapBounds.Upper
