module

public import ChainRecovery.Tables

/-!
# An exact count of the hard family by insertion and deletion
-/

@[expose] public section
noncomputable section

open Finset

namespace ChainRecovery

variable {n : ℕ}

namespace Hard

open scoped Classical

variable {B : Row n} {M : Placement n} {e : Edge n} {t : ℕ}

def family (B : Row n) (t : ℕ) :=
  ((board B).powersetCard t).filter (Matching B)

theorem mem_family : M ∈ family B t ↔ Matching B M ∧ M.card = t := by
  rw [family,mem_filter,mem_powersetCard]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.inside,h.2⟩,h.1⟩⟩

theorem empty_matching (B : Row n) : Matching B ∅ :=
  ⟨empty_subset _,by simp⟩

theorem singleton_matching (he : e ∈ board B) : Matching B {e} :=
  ⟨singleton_subset_iff.mpr he,by simp⟩

def fresh (B : Row n) (M : Placement n) :=
  ((univ \ B) \ M.image Prod.fst) ×ˢ (B \ M.image Prod.snd)

theorem mem_fresh : e ∈ fresh B M ↔
    e ∈ board B ∧ ∀ d ∈ M, ¬ (e.1 = d.1 ∨ e.2 = d.2) := by
  rw [fresh,mem_product,mem_sdiff,mem_sdiff (s:=B),board,mem_product]
  constructor
  · rintro ⟨⟨ha,h₁⟩,hb,h₂⟩
    refine ⟨⟨ha,hb⟩,fun d hd h => ?_⟩
    rcases h with h|h
    · exact h₁ (mem_image.mpr ⟨d,hd,h.symm⟩)
    exact h₂ (mem_image.mpr ⟨d,hd,h.symm⟩)
  rintro ⟨⟨ha,hb⟩,h⟩
  refine ⟨⟨ha,?_⟩,hb,?_⟩ <;> intro hd <;> obtain ⟨d,hd,he⟩ := mem_image.mp hd
  · exact h d hd (.inl he.symm)
  exact h d hd (.inr he.symm)

theorem fresh_card (hM : M ∈ family B t) :
    (fresh B M).card = (n - B.card - t) * (B.card - t) := by
  obtain ⟨hM,hc⟩ := mem_family.mp hM
  have ha : M.image Prod.fst ⊆ univ \ B := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (hM.inside hd)).1
  have hb : M.image Prod.snd ⊆ B := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (hM.inside hd)).2
  have h₁ : (M.image Prod.fst).card = M.card :=
    card_image_iff.mpr (fun i hi j hj h => hM.separate i hi j hj (.inl h))
  have h₂ : (M.image Prod.snd).card = M.card :=
    card_image_iff.mpr (fun i hi j hj h => hM.separate i hi j hj (.inr h))
  rw [fresh, card_product,card_sdiff_of_subset ha,card_sdiff_of_subset hb,
    card_sdiff_of_subset (subset_univ B), card_fin, h₁, h₂, hc]

theorem insert_fresh (hM : M ∈ family B t) (he : e ∈ fresh B M) :
    insert e M ∈ family B (t+1) ∧ e ∉ M := by
  obtain ⟨hM,hc⟩ := mem_family.mp hM
  obtain ⟨he,hn⟩ := mem_fresh.mp he
  have hne : e ∉ M := fun h => hn e h (.inl rfl)
  refine ⟨mem_family.mpr ⟨⟨insert_subset he hM.inside,?_⟩,
    by rw [card_insert_of_notMem hne,hc]⟩,hne⟩
  intro a ha b hb h
  rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
  · rfl
  · exact False.elim (hn b hb' h)
  · exact False.elim (hn a ha' (h.imp Eq.symm Eq.symm))
  exact hM.separate a ha' b hb' h

theorem erase_edge (hM : M ∈ family B (t+1)) (he : e ∈ M) :
    M.erase e ∈ family B t ∧ e ∈ fresh B (M.erase e) := by
  obtain ⟨hM,hc⟩ := mem_family.mp hM
  refine ⟨mem_family.mpr ⟨⟨(erase_subset _ _).trans hM.inside,?_⟩,?_⟩,
    mem_fresh.mpr ⟨hM.inside he,?_⟩⟩
  · exact fun a ha b hb => hM.separate a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
  · have h := card_erase_add_one he
    omega
  exact fun d hd h => (mem_erase.mp hd).1 (hM.separate e he d (mem_of_mem_erase hd) h).symm

theorem count_column (B : Row n) (t : ℕ) (e : Edge n) :
    ((family B t).filter fun M => e ∈ fresh B M).card =
    ((family B (t+1)).filter fun M => e ∈ M).card := by
  refine card_bij' (fun M _ => insert e M) (fun M _ => M.erase e) ?_ ?_ ?_ ?_
  · intro M h
    obtain ⟨hM,he⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(insert_fresh hM he).1,mem_insert_self _ _⟩
  · intro M h
    obtain ⟨hM,he⟩ := mem_filter.mp h
    exact mem_filter.mpr (erase_edge hM he)
  · intro M h
    obtain ⟨hM,he⟩ := mem_filter.mp h
    exact erase_insert (insert_fresh hM he).2
  exact fun _ h => insert_erase (mem_filter.mp h).2

private theorem double_count (A : Finset (Placement n)) (v : Placement n → Placement n) :
    ∑ e : Edge n, (A.filter fun M => e ∈ v M).card = ∑ M ∈ A, (v M).card := by
  simp only [card_filter]
  rw [sum_comm]
  simp [sum_ite_mem]

theorem count_step (B : Row n) (t : ℕ) :
    (family B t).card * ((n - B.card - t) * (B.card - t)) =
    (family B (t+1)).card * (t+1) := by
  have h := sum_congr (s₁ := (univ : Placement n)) rfl (fun e _ => count_column B t e)
  rw [double_count _ (fresh B),double_count _ (fun M => M)] at h
  rw [sum_const_nat (fun M hM => fresh_card hM),
    sum_const_nat (fun M hM => (mem_family.mp hM).2)] at h
  exact h

theorem family_count (B : Row n) (t : ℕ) :
    (family B t).card * t.factorial =
    (n - B.card).descFactorial t * B.card.descFactorial t := by
  induction t with
  | zero =>
    have h : family B 0 = {∅} := by
      ext M
      rw [mem_family,mem_singleton,card_eq_zero]
      exact ⟨And.right,fun h => ⟨h.symm ▸ empty_matching B,h⟩⟩
    simp [h]
  | succ t ih =>
    rw [Nat.factorial_succ, ← mul_assoc, ← count_step,
      Nat.descFactorial_succ,Nat.descFactorial_succ]
    calc
      _ = ((n - B.card - t) * (B.card - t)) *
        ((family B t).card * t.factorial) := by ring
      _ = _ := by rw [ih]; ring

end Hard

end ChainRecovery
