import HeapBounds.SortingCensus

/-! Exact finite sums as functions of the observed marks, with
the same normalization as the frontier ledger. -/
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Truncation.Concrete Truncation.Concrete.Boundary Upper Upper.Realization
open Inventory.Lower.Sorting Inventory.Lower.Sorting.Parents
open scoped Classical
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest

open HeldSites HeldSites.Calendar HeldSites.Calendar.Matching Inventory
open Inventory.Lower.Sorting.Parents.Tickets
local instance : Fintype State := alphabet
set_option linter.concreteInstances false

variable {k : ℕ}


open Series (Trace63 Array63)
open Truncation
attribute [local instance] Routed.states Routed.starts
variable [LinearOrder State]


omit [LinearOrder State] in
theorem sum_table {M : Type} [AddCommMonoid M] {n : ℕ} (f : Fin n → M) :
    (List.ofFn f).sum = ∑ i, f i := by
  rw [← List.toFinset_finRange, List.sum_toFinset _ (List.nodup_finRange _),List.ofFn_eq_map]

theorem observed_price (s : Sample k) (f : layer5.S → ℝ) :
    Routed.cost (Array63.histogram session63.value) f k s =
    (∑ i : Index63 k, f (raw63 s i)) / (2:ℝ)^k := by
  rw [Array63.sum]
  unfold Inventory.Stream.tally
  dsimp only
  rw [unpad63 (k:=k) (fun i => session63.value.observed f k i s) (by intro i hi; simp [Array63.observed,inert63 s hi])]
  simp only [Array63.observed,active63,Option.map_some,Option.getD_some,← mul_sum]
  ring

theorem entry63 (s : Sample k) (i : Index63 k) :
    Series.tariff k (pad63 i) s = 64 * pass63.fee (job63 s i) := by
  unfold Series.tariff Series.quoted63 Series.costAt63
  rw [show physical.route k s (pad63 i) = some (link63 s i) from link_eq s i]
  change 64 * Parents.rate joinCharge _ _ _ =
    64 * price63 (link63 s i).1 (row s (source63 s i true)) (row s (source63 s i false))
  rw [price63,row_mark,row_mark,source_eq,source_eq]
  rfl

theorem fee63 (s : Sample k) :
    Inventory.Stream.tally Series.tariff k s = 64 * (batch63 s).fee / (2:ℝ)^k := by
  unfold Inventory.Stream.tally
  have z (i : Fin (2^k)) (hi : 2^k/64 ≤ i.val) : Series.tariff k i s = 0 := by
    have e : physical.route k s i = none := by
      have n := mt (route_time s i).mp (not_lt.mpr hi)
      cases a : physical.route k s i <;> simp [a] at n ⊢
    simp [Series.tariff,Series.quoted63,Series.costAt63,e,Tickets.cost]
  rw [unpad63 (k:=k) _ z]
  simp only [entry63,← mul_sum,batch63,Upper.Task.batch,Upper.Task.price,jobs63,
    List.map_ofFn,sum_table,Function.comp_def]

def original63 (s : Sample k) := (∑ i : Index63 k,
  Routed.plain (raw63 s i) k) / (2:ℝ)^k

def reserved63 (s : Sample k) := (∑ i : Index63 k,
  WordPrice.reservation (fun j => Routed.change j k) (raw63 s i)) / (2:ℝ)^k

theorem base63_price (k : ℕ) :
    base63 k = fixed (k-1) + Inventory.avg (original63 (k:=k)) := by
  rw [base63,Routed.bill_cost]
  exact congrArg (fun x => fixed (k-1) + Inventory.avg x) (funext fun s => observed_price s _)

theorem first63_price (k : ℕ) : first63 k = Inventory.avg (reserved63 (k:=k)) := by
  rw [first63,Trace63.reserved_bill]
  exact congrArg Inventory.avg (funext fun s => observed_price s _)


end
end HeapBounds.HeldVisit.Physical

#print axioms HeapBounds.HeldVisit.Physical.fee63
#print axioms HeapBounds.HeldVisit.Physical.first63_price
