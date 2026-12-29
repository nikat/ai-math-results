import HeapBounds.SortingWires
import HeapBounds.PartnerRecord

/-! Assign the physical outputs of a 31-key calendar to the two
63-key matrices. The calendar reveals only the observable marks
and active positions to this matching pass. -/
namespace HeapBounds.HeldSites.Calendar.Series
open HeapBounds.Inventory HeapBounds.Inventory.Lower HeapBounds.Inventory.Lower.Sorting
open HeapBounds.Inventory.Lower.Sorting.Parents HeapBounds.Inventory.Lower.Sorting.Parents.Tickets
open HeapBounds.Truncation.Concrete HeapBounds.Truncation.Concrete.Boundary
open Filter Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false
local instance : Fintype State := alphabet
set_option linter.concreteInstances false

variable (p : Series) (k : ℕ) (s : Sample k)

def markAt (i : Fin (2^k)) := realizedAt (p.atSlot k i) s

def rawAt (i : Fin (2^k)) : State := (p.markAt k s i).getD (.inl default31)

def nameAt (i : Fin (2^k)) := normal (p.rawAt k s i)

theorem in_use (i : Fin (2^k)) : i ∈ p.used k s ↔ (p.markAt k s i).isSome = true := by
  cases e : p.atSlot k i s <;> simp [used,markAt,realizedAt,e]

theorem names_total [DecidableEq State] (x : State) :
    Fintype.card {i : p.used k s // p.nameAt k s i = x} = p.population x k s := by
  have a : Fintype.card {i : p.used k s // p.nameAt k s i = x} =
      ∑ i : p.used k s, if p.nameAt k s i = x then 1 else 0 := by
    rw [Fintype.card_subtype,sum_boole,Nat.cast_id]
  rw [a]
  have e := sum_attach (p.used k s) (fun i => if p.nameAt k s i = x then (1:ℕ) else 0)
  rw [attach_eq_univ] at e
  rw [e]
  rw [← show univ.filter (fun i => i ∈ p.used k s) = p.used k s by ext; simp, sum_filter]
  unfold population
  refine sum_congr rfl fun i _ => ?_
  simp only [in_use,nameAt,rawAt,markAt]
  obtain ⟨y,w⟩|w : (∃ y,realizedAt (p.atSlot k i) s = some y) ∨
      realizedAt (p.atSlot k i) s = none := by cases realizedAt (p.atSlot k i) s <;> simp
  · by_cases e : normal y = x <;> simp [w,e]
  · simp [w]

variable [LinearOrder State]

theorem routed : (p.parents.lot k s).Fits (fun i : p.used k s => p.nameAt k s i) :=
  p.parents.cuts.fits k s _ (p.names_total k s)

def route := numbered (p.parents.lot k s) (p.used k s) (p.nameAt k s) (p.routed k s)

theorem route_known {t : Sample k} (h : p.markAt k s = p.markAt k t) :
    p.route k s = p.route k t := by
  apply only_labels
  · have q (i) : p.population i k s = p.population i k t := by
      unfold population
      refine sum_congr rfl fun j _ => ?_
      rw [show realizedAt (p.atSlot k j) s = realizedAt (p.atSlot k j) t from congrFun h j]
    have a (i) : p.parents.cuts.population i k s = p.parents.cuts.population i k t := q i
    simp only [Parents.lot,Candidates.deck,unused,row,Candidates.strictPair,matrix,
      Candidates.rest,Candidates.first,Candidates.second,take,Candidates.pairs,
      Candidates.L,Candidates.R,total,select,a]
  · ext i
    rw [in_use,in_use,h]
  · funext i
    rw [nameAt,rawAt,h]
    rfl

end
end HeapBounds.HeldSites.Calendar.Series
