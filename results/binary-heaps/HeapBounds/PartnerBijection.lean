import HeapBounds.PartnerRecord

/-!
# Realizing coloured requests as a physical permutation

Map constrained requests into the available rows, separately for each
colour. Extend the resulting injection to fill all unassigned pairs.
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
open HeapBounds.Truncation.Concrete.Boundary

namespace Matching

def frequency {α γ : Type} [Fintype α] [DecidableEq γ] (m : α → γ) (z : γ) : ℕ :=
  ∑ i, if m i = z then 1 else 0

theorem frequency_eq {α γ : Type} [Fintype α] [DecidableEq γ] (m : α → γ) (z : γ) :
    frequency m z = Fintype.card {a // m a = z} := by
  rw [frequency,Fintype.card_subtype,
    show ∀ t : Finset α, t.card = ∑ _ ∈ t, (1:ℕ) from fun t => by simp, sum_filter]

theorem matching {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq γ] (m : α → γ) (r : β → γ)
    (h : ∀ z, frequency m z ≤ frequency r z) :
    ∃ g : α ↪ β, ∀ a, r (g a) = m a := by
  have e (z) : Nonempty ({x // m x = z} ↪ {y // r y = z}) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [← frequency_eq,← frequency_eq]
    exact h z
  let p z := Classical.choice (e z)
  let g (a : α) := (p (m a) ⟨a,rfl⟩).val
  have eq (a) : r (g a) = m a := (p _ _).property
  refine ⟨⟨g,?_⟩,eq⟩
  intro a b same
  have em : m a = m b := (eq a).symm.trans ((congrArg r same).trans (eq b))
  have g_eq (x : α) (z : γ) (hx : m x = z) : g x = (p z ⟨x,hx⟩).val := by
    subst z
    rfl
  rw [g_eq b (m a) em.symm] at same
  exact congrArg (fun x => x.val) ((p (m a)).injective
    (show p (m a) ⟨a,rfl⟩ = p (m a) ⟨b,em.symm⟩ from Subtype.ext same))

theorem fill {A B R γ : Type} [Fintype A] [Fintype B] [Fintype R] [DecidableEq γ]
    (m : A × Bool → γ) (r : B → γ)
    (size : Fintype.card ((A ⊕ R) × Bool) = Fintype.card B)
    (h : ∀ z, frequency m z ≤ frequency r z) :
    ∃ f : ((A ⊕ R) × Bool) ≃ B, ∀ a d, r (f (.inl a,d)) = m (a,d) := by
  obtain ⟨g,good⟩ := matching m r h
  let e := Fintype.equivOfCardEq size
  let j : A × Bool → (A ⊕ R) × Bool := fun x => (.inl x.1,x.2)
  let F : (A ⊕ R) × Bool → B := fun x =>
    match x with | (.inl a,d) => g (a,d) | (.inr _,_) => e x
  have inj : Set.InjOn F (Set.range j) := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ h
    exact congrArg j (g.injective (show g a = g b from h))
  have sm : Set.MapsTo F (Set.range j) (univ : Finset B) := fun _ _ => mem_univ _
  rw [← card_univ (α:=B)] at size
  obtain ⟨w,hw⟩ := sm.exists_equiv_extend_of_card_eq size inj
  refine ⟨w.trans ⟨fun v => v.val,fun b => ⟨b,mem_univ b⟩,fun _ => rfl,fun _ => rfl⟩,?_⟩
  intro a d
  exact (congrArg r (hw (j (a,d)) ⟨(a,d),rfl⟩)).trans (good (a,d))

end Matching

end
end HeapBounds.HeldSites.Calendar
#print axioms HeapBounds.HeldSites.Calendar.Matching.fill
