import HeapBounds.PartnerSheet

/-!
# A disjoint table determined by the allocation book

All choices are functions of the observed code table and the integer
quotas. Thus they are unchanged on the required resampling fibres.
-/
namespace HeapBounds.HeldSites.Calendar
open HeapBounds.Shuffle HeapBounds.Seven HeapBounds.EarlyProgram HeapBounds.MarkedBuild
open HeapBounds.Inventory HeapBounds.Inventory.Lower.Fifteen
open HeapBounds.Inventory.Lower.Fifteen.Allocation HeapBounds.HeldVisit
open HeapBounds.HeldVisit.Posterior.Exact.Twin31 (Input)
open HeapBounds.HeldVisit.Posterior.Exact.Transfer31 (Balanced order)
open scoped Classical
noncomputable section

open Finset
open HeapBounds.Inventory.Lower (Raw norm units aligned capHeld held)
open HeapBounds.Inventory.Lower.Sorting.Runs
open HeapBounds.Inventory.Lower.Fifteen.Allocation.Partners
open HeapBounds.Truncation.Concrete.Boundary hiding ordinary

namespace Matching

variable {k : ℕ} {b : Amounts} {r : Index k → Option ℕ}

namespace Sheet

variable (u : Sheet b r)

def place (x : b.Jobs) : Slot k where
  i := (u.rows (x,false)).val
  j := (u.rows (x,true)).val
  y := (u.top x).val
  left := (u.rows _).isLt
  right := (u.rows _).isLt
  diff := by
    intro h
    have eq : (x,false) = (x,true) := u.rows.injective (Fin.ext h)
    cases eq
  last := (u.top _).isLt

def flag (x : b.Jobs) := (r (u.rows (x,false))).isNone

theorem apart {x y : b.Jobs} (h : x ≠ y) : Apart (u.place x) (u.place y) := by
  have diff (i j : Bool) : (u.rows (x,i)).val ≠ (u.rows (y,j)).val :=
    fun a => h (congrArg Prod.fst (u.rows.injective (Fin.ext a)))
  exact ⟨diff _ _,diff _ _,diff _ _,diff _ _,fun a => h (u.top.injective (Fin.ext a))⟩

def atIndex (i : Top k) : Slot k × Bool :=
  let x := u.top.symm i
  (u.place x,u.flag x)

theorem disjoint {i j : Top k} (h : i ≠ j) :
    Apart (u.atIndex i).1 (u.atIndex j).1 := u.apart (u.top.symm.injective.ne h)

end Sheet

variable {s t : Sample k}

theorem enabled (u : Sheet b (pool s)) (x : b.Jobs) :
    (u.place x).enabled (u.flag x) s := by
  constructor
  · change if (pool s (u.rows (x,false))).isNone then Reserved s _ else Allocation.ordinary s _
    cases e : pool s (u.rows (x,false)) with
    | none => exact (none_iff _ _).mp e
    | some j => exact ((some_iff _ _ _).mp e).1
  · have ne : pool s (u.rows (x,true)) ≠ none := by
      cases x with
      | inl x => rw [u.fixed]; simp [Amounts.need]
      | inr j => exact u.extra j true
    cases e : pool s (u.rows (x,true)) with
    | none => contradiction
    | some j => exact ((some_iff _ _ _).mp e).1

theorem offer_eq (h : SameBook s t) (i : ℕ) : offer s i = offer t i := by
  by_cases m : Allocation.ordinary s i
  · have n := (h.toAlike.ordinary_eq i).mp m
    rw [offer,offer,ite_eq_left m,ite_eq_left n,h.codes i m]
  · have n := (h.toAlike.ordinary_eq i).not.mp m
    rw [offer,offer,ite_eq_right m,ite_eq_right n]

theorem pool_eq (h : SameBook s t) : pool s = pool t := funext fun i => offer_eq h i

theorem quota_eq (h : SameBook s t) : quota s = quota t := by
  have eq (P) : Partners.tally P k s = Partners.tally P k t := by
    rw [tally_eq,tally_eq]
    simp only [offer_eq h]
  simp only [quota,booking,prior,excess,byCode,use13,demand13,use18,demand18,mixed,
    left13,left18,remaining13,within,Lower.aligned,stock,rem18,Lower.Sorting.Runs.amount,
    crossing,sortedSize,doneCount,eq,h.toAlike.held_eq]

theorem stable {b' : Amounts} {r' : Index k → Option ℕ} (h : Feasible b r)
    (h' : Feasible b' r') (eq : b = b') (e : r = r') (i : Top k) :
    (sheet h).atIndex i = (sheet h').atIndex i := by
  subst b' r'
  rfl

end Matching

end
end HeapBounds.HeldSites.Calendar
#print axioms HeapBounds.HeldSites.Calendar.Matching.enabled
#print axioms HeapBounds.HeldSites.Calendar.Matching.quota_eq
