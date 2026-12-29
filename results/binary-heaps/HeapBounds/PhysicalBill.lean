import HeapBounds.PhysicalFifteens

/-! The exact prefix charges and the information observable at the second allocation. -/
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Posterior.Exact Encoding Upper Upper.Realization
open HeldSites HeldSites.Calendar HeldSites.Calendar.Matching Inventory
open Inventory.Lower.Fifteen Inventory.Lower.Fifteen.Allocation
open scoped Classical
noncomputable section
set_option maxHeartbeats 260000
set_option maxRecDepth 12000
set_option Elab.async false

variable {k : ℕ} {s t : Inventory.Sample k}



open Inventory.Lower (units)
def extra15 (s : Sample k) (i : Mid k) :=
  let t := Allocation.row s i.val
  if Reserved s i.val then 0 else pathCharge (marks t.a) (marks t.b) (observe t.x t.a t.b)

def wide (i : Mid k) : Fin (2^k) := ⟨i.val,by have := i.isLt; omega⟩

theorem amount15 (s : Sample k) :
    (∑ i, 32 * (extra15 s i : ℝ)) =
      ∑ i, 32 * Lower.Fifteen.read allRows feeTest k i s := by
  let active := univ.filter (fun i : Fin (2^k) => i.val < 2^k/16)
  have u : (∑ i ∈ active, 32 * Lower.Fifteen.read allRows feeTest k i s) =
      ∑ i, 32 * Lower.Fifteen.read allRows feeTest k i s := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    have h : ¬Allocation.ordinary s i.val := fun a => hi (mem_filter.mpr ⟨mem_univ _,a.1⟩)
    simp [Lower.Fifteen.read,allRows,h]
  rw [← u]
  refine sum_bij (fun i _ => wide i) ?_ ?_ ?_ ?_
  · exact fun i _ => mem_filter.mpr ⟨mem_univ _,i.isLt⟩
  · exact fun _ _ _ _ h => Fin.ext (congrArg (@Fin.val (2^k)) h)
  · exact fun i hi => ⟨⟨i,(mem_filter.mp hi).2⟩,mem_univ _,rfl⟩
  · intro i _
    by_cases h : Reserved s i.val
    · have no : ¬Allocation.ordinary s (wide i).val := fun a => a.2 h
      simp [extra15,h,Lower.Fifteen.read,allRows,no]
    · have yes : Allocation.ordinary s (wide i).val := ⟨i.isLt,h⟩
      simp only [extra15,ite_eq_right h,Lower.Fifteen.read,allRows,ite_eq_left yes]
      rfl

theorem units_add (k x y : ℕ) : units k (x+y) = units k x + units k y := by
  simp only [units,Nat.cast_add,mul_add,add_div]

theorem fee15_eq (s : Sample k) :
    units k (∑ i, fee15 s i) = rootCost k s + readyCost k s := by
  have h : (∑ i, fee15 s i) = 2^k/16 + ∑ i, extra15 s i := by
    change (∑ i, (1 + extra15 s i)) = _
    rw [sum_add_distrib]
    simp [Mid]
  rw [h,units_add,rootCost,readyCost,← amount15]
  unfold units
  rw [Nat.cast_sum,mul_sum]

theorem note_book (hk : 5 ≤ k) (e : notes s = notes t) : SameBook s t := by
  obtain ⟨a,b⟩ := Prod.mk.inj e
  have h := same7 hk a
  refine ⟨h,?_⟩
  intro x u
  have r : pairSite s u.1 = pairSite t u.1 := by
    unfold pairSite
    dsimp only
    simp only [h.sources]
  let i : Mid k := ⟨x,u.1⟩
  have f (z : Sample k) (j : Allocation.ordinary z x) :
      recorded15 z i = trace ((fromRow z u.1).make stop) (value z) := by
    have no : ¬Reserved z i.val := j.2
    simp only [recorded15,planned,stage,decide_eq_false no,Bool.false_eq_true,ite_false]
  have eq := congrFun b i
  rw [f _ u,f _ ((h.ordinary_eq x).mp u)] at eq
  have q : fromRow s u.1 = fromRow t u.1 := by simp only [fromRow,r]
  rw [← q] at eq
  have g := (Calendar.ready (fromRow s u.1) (v:=value s) (w:=value t) (f:=stop) (g:=stop) eq).2
  obtain ⟨x₁,a₁,b₁⟩ := row_values s u.1
  obtain ⟨x₂,a₂,b₂⟩ := row_values t u.1
  rw [← q] at x₂ a₂ b₂
  rw [Calendar.tag,x₁,a₁,b₁,Calendar.tag,x₂,a₂,b₂] at g
  exact g

def fee31 (s : Sample k) (i : Matching.Top k) := (chosen s i).1.charge (chosen s i).2 s

theorem amount31 (s : Sample k) : (∑ i, fee31 s i) = physical.charges k s := by
  have u : (∑ i ∈ physical.used k s, spent (physical.atSlot k i) s) =
      ∑ i, spent (physical.atSlot k i) s := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    have h := (seen s i).not.mp hi
    simp [spent,Matching.physical,Matching.read,h]
  rw [Series.charges,← u]
  refine sum_bij (fun i _ => expand i) ?_ ?_ ?_ ?_
  · exact fun i _ => (seen _ _).mpr i.isLt
  · exact fun _ _ _ _ h => Fin.ext (congrArg (@Fin.val (2^k)) h)
  · exact fun i hi => ⟨⟨i,(seen _ _).mp hi⟩,mem_univ _,rfl⟩
  · intro i _
    rw [spent,chosen_eq]
    rfl

end
end HeapBounds.HeldVisit.Physical


#print axioms HeapBounds.HeldVisit.Physical.note_book
