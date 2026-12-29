import HeapBounds.SortingRole5
import HeapBounds.PairingSix

/-! The role census for the first cut. Only active labels have
to be reconstructed by the actual placement procedure. -/
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Truncation.Concrete Truncation.Concrete.Boundary Upper Upper.Realization
open Inventory.Lower.Sorting Inventory.Lower.Sorting.Parents
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000
set_option Elab.async false
open HeldSites.Calendar.Matching (frequency frequency_eq)
open Inventory Inventory.Pairing Upper.Wake
local instance countFiveStates : Fintype State := alphabet
set_option linter.concreteInstances false
attribute [local instance] Routed.states
variable {k : ℕ} [LinearOrder State] [LinearOrder layer5.S]


local instance eq5 : DecidableEq layer5.S := LinearOrder.toDecidableEq

def plan5 : Plan layer5.S := five session63.population limit63

theorem stage5 : Six plan5 := Pairing.six limit63 Physical.law63

theorem count5 (s : Sample k) (fallback i : layer5.S) (r : Role) (h : r ≠ .retired) :
    frequency (fun j => tag5 fallback (raw63 s j)) (r,i) =
      if role5 i = r then session63.population i k s else 0 := by
  rw [census63,← frequency_eq]
  have e (j : Index63 k) :
      tag5 fallback (raw63 s j) = (r,i) ↔ role5 i = r ∧ canon63 s j = i := by
    unfold tag5
    dsimp only
    change (if role5 (canon63 s j) = .retired then (Role.retired,fallback) else
      (role5 (canon63 s j),canon63 s j)) = (r,i) ↔ _
    by_cases q : canon63 s j = i
    · rw [q]
      split <;> simp [*,Ne.symm h]
    · split <;> simp [q,Ne.symm h]
  simp only [HeldSites.Calendar.Matching.frequency,e]
  split <;> simp [*]

omit [LinearOrder State] [LinearOrder layer5.S] in
theorem roles5 (i : layer5.S) (m : ℕ) :
    ((if role5 i = .left then m else 0) =
        (if scoreX i then m else 0) + (if scoreZ i then m else 0)) ∧
    ((if role5 i = .right then m else 0) = (if highPrefix i then m else 0)) ∧
    ((if role5 i = .keep then m else 0) = (if scoreV i then m else 0)) ∧
    ((if scoreX i then (if role5 i = .left then m else 0) else 0) =
        (if scoreX i then m else 0)) := by
  by_cases h : unreserved i = true
  · have h0 : highPrefix i = false := by
      rcases i with t | (⟨u,v⟩|⟨u,v⟩)
      · contradiction
      · rfl
      · rfl
    simp only [role5,scoreX,scoreZ,scoreV,h,h0,Bool.true_and,Bool.false_eq_true,
      ite_true,ite_false,decide_eq_true_eq]
    rcases lt_trichotomy (score63 i) 9 with hl|he|hg
    · have h₁ : score63 i ≤ 8 := by omega
      simp [hl.le,h₁,hl.ne,not_lt.mpr hl.le]
    · simp [he]
    · have h₁ : ¬score63 i ≤ 8 := by omega
      simp [hg.ne',h₁,hg,not_le.mpr hg]
  · simp only [role5,scoreX,scoreZ,scoreV,Bool.eq_false_iff.mpr h,Bool.false_and,
        Bool.false_eq_true,ite_false,add_zero]
    split <;> simp

theorem counted5 (s : Sample k) (fallback : layer5.S) :
    plan5.Counts k s (fun j => tag5 fallback (raw63 s j)) scoreX := by
  refine ⟨⟨canon63 s,fun i => (census63 s i).symm⟩,?_,?_,?_,?_⟩
  all_goals intro i; rw [count5 _ _ _ _ (by decide)]
  · exact (roles5 _ _).1
  · exact (roles5 _ _).2.1
  · exact (roles5 _ _).2.2.1
  · exact (roles5 _ _).2.2.2

theorem ready5 (s : Sample k) (fallback : layer5.S) (d : ℕ) :
    plan5.Ready k s (Row.label (s:=Shelf.base) normal63 fallback) scoreX
      ((List.ofFn (actual63 s)).map (row5 d)) := by
  apply Plan.of_index (counted5 s fallback) (by simp)
  intro i
  simp only [List.get_eq_getElem,List.getElem_map,List.getElem_ofFn,row5_label]
  rfl

theorem ready5_marks (s : Sample k) (fallback : layer5.S) :
    plan5.Ready k s (tag5 fallback) scoreX (marks63 s) := by
  apply Plan.of_index (counted5 s fallback) (number63 s)
  intro i
  rw [List.get_eq_getElem]
  simp only [marks63,Upper.Task.marks,jobs63,List.getElem_map,List.getElem_ofFn]
  rfl


theorem ready5_rows (s : Sample k) (fallback : layer5.S) (d : ℕ)
    (zs : List Out63) (hz : zs.map pass63.mark = marks63 s) :
    plan5.Ready k s (Row.label (s:=Shelf.base) normal63 fallback) scoreX (zs.map (row5 d)) := by
  have q := ready5_marks s fallback
  have e : zs.map (Row.label (s:=Shelf.base) normal63 fallback ∘ row5 d) =
      (marks63 s).map (tag5 fallback) := by
    rw [← hz,List.map_map]
    simp only [Function.comp_def,row5_label]
    rfl
  apply Plan.of_map (ys:=(marks63 s).map (tag5 fallback))
  · change plan5.Ready k s id scoreX _
    apply Plan.of_index q (by simp)
    intro i
    simp
  · erw [List.map_map]
    exact e

end
end HeapBounds.HeldVisit.Physical

#print axioms HeapBounds.HeldVisit.Physical.ready5
#print axioms HeapBounds.HeldVisit.Physical.counted5
