import HeapBounds.PartnerMeter

/-!
# Identifying the charges read by the sequential stream

On a selected site the local rank observation agrees with the embeddings
in the array, including the ordinary codes used in the canonical price.
-/
namespace HeapBounds.HeldSites.Calendar
open HeapBounds.Shuffle HeapBounds.Seven HeapBounds.EarlyProgram HeapBounds.MarkedBuild
open HeapBounds.Inventory HeapBounds.Inventory.Lower.Fifteen
open HeapBounds.Inventory.Lower.Fifteen.Allocation HeapBounds.HeldVisit
open HeapBounds.HeldVisit.Posterior.Exact.Twin31 (Input)
open HeapBounds.HeldVisit.Posterior.Exact.Transfer31 (Balanced order)
open scoped Classical
noncomputable section

open Finset Encoding
open HeapBounds.HeldVisit.Posterior.Exact (Price)
open HeapBounds.Truncation.Concrete HeapBounds.Truncation.Concrete.Swap

variable {k : ℕ} {p : Slot k} {s : Sample k} {d : Bool} {a : Branch k}

theorem Slot.high (q : Slot k) : 4 ≤ k := by
  by_contra! h
  have b : 2^k ≤ (2:ℕ)^4 := Nat.pow_le_pow_right (by decide) h.le
  have := q.last
  omega

theorem Slot.active (h : p.enabled d s) : Meter.active d (p.ranks s) := by
  intro hd
  subst d
  exact held_active p.high p s h

theorem Slot.bid_eq : Meter.bid d (p.ranks s) = p.step d s := by
  cases d
  · obtain ⟨a,b⟩ := pair_codes p s
    simp only [Meter.bid,Bool.false_eq_true,ite_false,a,b,Slot.step]
  · simp only [Meter.bid,ite_true,held_code p s,Slot.step]

theorem Slot.result_eq : Meter.result d (p.ranks s) = read31 (p.output d s) := by
  cases d <;> rfl

abbrev Contract := Step thirtyOne.S 17

def costAt (a : Branch k) (g : Contract → ℝ) (s : Sample k) : ℝ :=
  match a s with
  | none => 0
  | some (p,d) => g (p.step d s)

def spent (a : Branch k) (s : Sample k) : ℕ :=
  match a s with
  | none => 0
  | some (p,d) => p.charge d s

def realizedAt (a : Branch k) (s : Sample k) : Option thirtyOne.S :=
  (a s).map fun z => read31 (z.1.output z.2 s)

theorem Predictable.fee (h : Predictable a) (s : Sample k) :
    sample a Meter.fee.price s = costAt a Step.fee s ∧
    sample a Meter.fee.paid s = spent a s := by
  cases z : a s with
  | none => simp [sample,costAt,spent,z]
  | some r =>
    obtain ⟨q,w⟩ := r
    have m := Slot.active (h.enabled s q w z)
    simp only [sample,costAt,spent,z,Meter.fee,Meter.on,m,ite_true,Slot.bid_eq]
    exact ⟨trivial,rfl⟩

theorem Predictable.mark (h : Predictable a) (f : Price) (rel : Related r31.state f f)
    (unit : ∀ x, f x ∈ Set.Icc 0 1) (s : Sample k) :
    sample a (Meter.mark f rel unit).price s = costAt a (fun x => x.out.eval f) s ∧
    sample a (Meter.mark f rel unit).paid s =
      (match realizedAt a s with | none => 0 | some x => f x) := by
  cases z : a s with
  | none => simp [sample,costAt,realizedAt,z]
  | some r =>
    obtain ⟨q,w⟩ := r
    have m := Slot.active (h.enabled s q w z)
    simp only [sample,costAt,realizedAt,z,Meter.mark,Meter.on,m,ite_true,Slot.bid_eq,
      Slot.result_eq]
    exact ⟨trivial,rfl⟩

end
end HeapBounds.HeldSites.Calendar
#print axioms HeapBounds.HeldSites.Calendar.Predictable.fee
#print axioms HeapBounds.HeldSites.Calendar.Predictable.mark
