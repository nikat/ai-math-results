import HeapBounds.SortingRead
import HeapBounds.SortingConditional

/-! Connect the selected pairs to real physical inputs. Every
active pair has two actual 31-key rows, with no row used twice. -/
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

abbrev Index63 (k : ℕ) := Fin (2^k/64)

theorem even_at (hk : 6 ≤ k) (s : Sample k) :
    Even (Fintype.card (physical.used k s)) := by
  rw [Fintype.card_coe,Matching.count,Nat.even_iff]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add]
  norm_num
  omega

theorem enough63 (i : Index63 k) : 6 ≤ k := by
  by_contra h
  have a : 2^k ≤ (2:ℕ)^5 :=
    Nat.pow_le_pow_right (by decide) (show k ≤ 5 by omega)
  norm_num at a
  have := i.isLt
  omega

theorem names63 {s t : Sample k} (e : row s = row t) :
    physical.markAt k s = physical.markAt k t := by
  funext i
  by_cases h : i.val < 2^k/32
  · let j : Top k := ⟨i.val,h⟩
    have q : expand j = i := rfl
    have a := row_mark s j
    rw [e,row_mark,q] at a
    have b := (physical.in_use k s i).mp ((seen _ _).mpr h)
    have c := (physical.in_use k t i).mp ((seen _ _).mpr h)
    unfold Series.rawAt at a
    cases x : physical.markAt k s i <;> cases y : physical.markAt k t i <;>
      simp [x,y] at a b c ⊢
    exact a.symm
  · have a := mt (physical.in_use k s i).mpr (mt (seen _ _).mp h)
    have b := mt (physical.in_use k t i).mpr (mt (seen _ _).mp h)
    cases x : physical.markAt k s i <;> cases y : physical.markAt k t i <;>
      simp [x,y] at a b ⊢

variable [LinearOrder State] (s : Sample k)
theorem route_time (i : ℕ) : (physical.route k s i).isSome = true ↔ i < 2^k/64 := by
  by_cases h : Even (Fintype.card (physical.used k s))
  · have eq := physical.route_size k s h
    rw [Matching.count] at eq
    have e : Fintype.card (physical.parents.lot k s).Slots = 2^k/64 := by omega
    unfold Series.route numbered
    rw [dite_eq_left h]
    by_cases g : i < Fintype.card (physical.parents.lot k s).Slots
    · rw [dite_eq_left g]
      exact iff_of_true rfl (e ▸ g)
    · rw [dite_eq_right g]
      exact iff_of_false Bool.false_ne_true (e ▸ g)
  · have a : ¬ i < 2^k/64 := fun hi => h (even_at (enough63 ⟨i,hi⟩) s)
    unfold Series.route numbered
    rw [dite_eq_right h]
    simp [a]

theorem exists_link (i : Index63 k) : ∃ q, physical.route k s i = some q := by
  have a := (route_time s i).mpr i.isLt
  cases h : physical.route k s i <;> simp [h] at a ⊢

def link63 (i : Index63 k) := (exists_link s i).choose

theorem link_eq (i : Index63 k) : physical.route k s i = some (link63 s i) :=
  (exists_link s i).choose_spec

def source63 (i : Index63 k) (b : Bool) : Top k :=
  ⟨((link63 s i).2 b).val,(seen s _).mp (physical.route_used k s (link_eq s i) b)⟩

theorem source_eq (i : Index63 k) (b : Bool) : expand (source63 s i b) = (link63 s i).2 b := rfl

theorem separated63 {i j : Index63 k} {b c : Bool} (e : source63 s i b = source63 s j c) :
    i = j ∧ b = c := by
  have z := congrArg expand e
  rw [source_eq,source_eq] at z
  have r := physical.route_injective k s (link_eq s i) (link_eq s j) z
  exact ⟨Fin.ext r.1,r.2⟩


end
end HeapBounds.HeldVisit.Physical

#print axioms HeapBounds.HeldVisit.Physical.separated63
