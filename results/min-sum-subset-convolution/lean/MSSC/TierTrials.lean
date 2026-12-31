import MSSC.TierBudget
import MSSC.TierScan

/-! Every split starts with all of its probe cells open. A new
modulus is selected on the remaining cells, keeping the same moving
pools even after a cell has closed. -/
namespace MSSC.Covering.Tier.Plan
open Mixed Quota ExactFilter RAM.Flow

variable {n : Nat} (s : Plan n) (F : Fin n → Bool)
  (maps : Nat → MapSpec n)

open Cells

variable (β k : Nat) (f g h : Table n) {J : Nat}

def groups := s.active F (fun _ => true) maps

theorem groups_perm : (s.groups F maps).flatten.Perm s.cuts := by
  rw [groups,active,List.filter_eq_self.mpr,← List.flatMap_def]
  · exact s.probes_perm F _ maps
  · intro c hc
    obtain ⟨_,_,rfl⟩ := (s.mem_cells F _ (s.stageMap F maps)).mp hc
    rfl

theorem groups_legal : ∀ c ∈ s.groups F maps, ∀ x ∈ c, Legal x := by
  intro c hc x hx
  exact splitCuts_legal ((s.groups_perm F maps).mem_iff.mp
    (List.mem_flatten.mpr ⟨c,hc,hx⟩))

def tests (J : Nat) (hj : 0 < J) (whole : s.Whole F) :
    List (Trial (residual β f g k h)) :=
  if ok : InRange β k h then
    ExactFilter.trials (shiftedInputForm β f g k h s.r)
      (s.ready F (fun _ => true) maps β k f g h ok whole hj)
  else [Trial.exact _]

theorem tests_complete (hj : 0 < J) (whole : s.Whole F) :
    let ts := s.tests F maps β k f g h J hj whole
    let cs := s.groups F maps
    (passes ts cs).2 = [] ∧ finish ts cs = (passes ts cs).1 := by
  unfold tests
  split
  · next ok => exact s.retries F (fun _ => true) maps β k f g h ok whole hj
  · let r := residual β f g k h
    have allgood (c : List (Cut n)) : good (Trial.exact r) c = true :=
      good_if_zero _ c (fun _ he => of_decide_eq_true (List.mem_filter.mp he).2)
    have none : pending (Trial.exact r) (s.groups F maps) = [] := by
      simp [pending,allgood]
    have empty : (passes [Trial.exact r] (s.groups F maps)).2 = [] := by
      rw [passes,none]; rfl
    unfold r at empty
    exact ⟨empty,by simp [finish,empty,closed]⟩

theorem reached_tests (hj : 0 < J) (whole : s.Whole F) (ok : InRange β k h) :
    s.tests F maps β k f g h J hj whole =
      ExactFilter.trials (shiftedInputForm β f g k h s.r)
        (s.ready F (fun _ => true) maps β k f g h ok whole hj) := by
  rw [tests,dite_eq_left ok]

def keptGroups (J : Nat) (hj : 0 < J) (whole : s.Whole F) :=
  (passes (s.tests F maps β k f g h J hj whole) (s.groups F maps)).1

theorem kept_spec (hj : 0 < J) (whole : s.Whole F) :
    (∀ c ∈ s.keptGroups F maps β k f g h J hj whole,
      (∀ x ∈ c, Legal x) ∧ (c.map (residual β f g k h)).sum = 0) ∧
    (∀ x ∈ s.cuts, residual β f g k h x = 0 →
      x ∈ (s.keptGroups F maps β k f g h J hj whole).flatten) := by
  unfold keptGroups
  rw [←(s.tests_complete F maps β k f g h hj whole).2]
  exact ⟨finish_spec _ _ (s.groups_legal F maps),
    fun x hx hz => finish_keeps _ _ x ((s.groups_perm F maps).mem_iff.mpr hx) hz⟩

end MSSC.Covering.Tier.Plan
