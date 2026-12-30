module

public import ChainRecovery.Core

/-!
# Splitting equal columns into groups and testing for a hit
-/

@[expose] public section
noncomputable section

open Finset

namespace ChainRecovery

variable {n : ℕ}

open scoped Classical

/-- A partition with a size bound. -/
structure Division (C : Row n) (L : ℕ) where
  groups : Finset (Row n)
  covers : groups.biUnion id = C
  separate : (↑groups : Set (Row n)).PairwiseDisjoint id
  sizes : ∀ g ∈ groups, 0 < g.card ∧ g.card ≤ L

namespace Division

variable {C : Row n} {L : ℕ} {β : Type}

theorem subset (p : Division C L) {g : Row n} (hg : g ∈ p.groups) : g ⊆ C :=
  fun x hx => by rw [← p.covers]; exact mem_biUnion.mpr ⟨g,hg,hx⟩

theorem distribute (p : Division C L) (f : Fin n → ℝ) :
    ∑ x ∈ C, f x = ∑ g ∈ p.groups, ∑ x ∈ g, f x := by
  conv_lhs => rw [← p.covers]
  exact sum_biUnion p.separate

theorem sum_size (p : Division C L) : ∑ g ∈ p.groups, (g.card : ℝ) = C.card := by
  simpa using (p.distribute fun _ => 1).symm

def Uniform (p : Division C L) (u : Fin n → β) : Prop :=
  ∀ g ∈ p.groups, ∀ x ∈ g, ∀ y ∈ g, u x = u y

theorem exists_uniform [DecidableEq β] (C : Row n) (u : Fin n → β) (hL : 0 < L) :
    ∃ p : Division C L, p.Uniform u ∧
      p.groups.card * L ≤ C.card + (C.image u).card * L := by
  refine Finset.strongInductionOn C ?_
  intro C ih
  ·
    rcases C.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact ⟨⟨∅, by simp, by simp, by simp⟩, by simp [Uniform], by simp⟩
    let A := C.filter fun y => u y = u x
    have hA : A ⊆ C := filter_subset _ _
    have ha : 0 < A.card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    obtain ⟨g,hg,hsize⟩ := exists_subset_card_eq (min_le_right L A.card)
    have hgC := hg.trans hA
    have hg0 : 0 < g.card := hsize.symm ▸ lt_min hL ha
    have hprev : C \ g ⊂ C := by
      obtain ⟨j,hj⟩ := card_pos.mp hg0
      exact (ssubset_iff_of_subset sdiff_subset).mpr
        ⟨j,hgC hj,fun h => (mem_sdiff.mp h).2 hj⟩
    obtain ⟨p,hp,hn⟩ := ih (C \ g) hprev
    have hd (b) (hb : b ∈ p.groups) : Disjoint g b :=
      (sdiff_disjoint (s := g) (t := C)).symm.mono_right (p.subset hb)
    have hnot : g ∉ p.groups := by
      intro he
      obtain ⟨j,hj⟩ := card_pos.mp hg0
      exact disjoint_left.mp (hd g he) hj hj
    have sep : (↑(insert g p.groups : Finset (Row n)) : Set (Row n)).PairwiseDisjoint id := by
      intro a ha b hb hne
      rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
      · exact False.elim (hne rfl)
      · exact hd _ hb
      · exact (hd _ ha).symm
      exact p.separate ha hb hne
    have cov : (insert g p.groups).biUnion id = C := by
      rw [biUnion_insert, p.covers, id_eq, union_comm, sdiff_union_of_subset hgC]
    have sz : ∀ b ∈ insert g p.groups, 0 < b.card ∧ b.card ≤ L := by
      intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · exact ⟨hg0,hsize.le.trans (min_le_left _ _)⟩
      exact p.sizes b hb
    refine ⟨⟨insert g p.groups,cov,sep,sz⟩,?_,?_⟩
    · intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · exact fun _ hi _ hj => (mem_filter.mp (hg hi)).2.trans (mem_filter.mp (hg hj)).2.symm
      exact hp b hb
    · change (insert g p.groups).card * L ≤ _
      rw [card_insert_of_notMem hnot, Nat.add_mul, Nat.one_mul]
      have hc := card_sdiff_add_card_eq_card hgC
      have hm : (C \ g).image u ⊆ C.image u := image_mono u sdiff_subset
      by_cases hlg : L ≤ A.card
      · rw [min_eq_left hlg] at hsize
        have h' := Nat.mul_le_mul_right L (card_le_card hm)
        omega
      · rw [min_eq_right (le_of_not_ge hlg)] at hsize
        have eq := eq_of_subset_of_card_le hg hsize.ge
        have hlt : (C \ g).image u ⊂ C.image u := by
          refine (ssubset_iff_of_subset hm).mpr ⟨u x,mem_image_of_mem _ hx,?_⟩
          intro h
          obtain ⟨y,hy,hyx⟩ := mem_image.mp h
          exact (mem_sdiff.mp hy).2 (eq.symm ▸ mem_filter.mpr ⟨(mem_sdiff.mp hy).1,hyx⟩)
        have h' := Nat.mul_le_mul_right L (Nat.succ_le_of_lt (card_lt_card hlt))
        rw [Nat.succ_mul] at h'
        omega

/-- Retain all labels in the groups with a hit. -/
def kept (p : Division C L) (X : Row n) : Row n :=
  (p.groups.filter fun g => ¬Disjoint X g).biUnion id

theorem kept_sub (p : Division C L) (X : Row n) : p.kept X ⊆ C := by
  intro j hj
  obtain ⟨g,hg,hj⟩ := mem_biUnion.mp hj
  exact p.subset (mem_filter.mp hg).1 hj

theorem sub_kept (p : Division C L) (X : Row n) : X ∩ C ⊆ p.kept X := by
  intro j hj
  obtain ⟨hj,hc⟩ := mem_inter.mp hj
  rw [← p.covers] at hc
  obtain ⟨g,hg,hgj⟩ := mem_biUnion.mp hc
  exact mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨hg,fun h => disjoint_left.mp h hj hgj⟩,hgj⟩

theorem kept_sum (p : Division C L) {u : Fin n → ℝ} (hu : p.Uniform u)
    (hu0 : ∀ i, 0 ≤ u i) (X : Row n) :
    ∑ j ∈ p.kept X, u j ≤ (L : ℝ) * ∑ j ∈ X ∩ C, u j := by
  have eq : ∑ j ∈ X ∩ C, u j = ∑ g ∈ p.groups, ∑ j ∈ X ∩ g, u j := by
    simpa [Finset.sum_ite_mem, inter_comm] using
      p.distribute (fun j => if j ∈ X then u j else 0)
  have hs : (↑(p.groups.filter fun g => ¬Disjoint X g) : Set (Row n)).PairwiseDisjoint id := by
    intro a ha b hb hn
    exact p.separate (mem_filter.mp ha).1 (mem_filter.mp hb).1 hn
  rw [eq, mul_sum, kept, sum_biUnion hs, sum_filter]
  apply sum_le_sum
  intro g hg
  by_cases h : Disjoint X g
  · simp [h, disjoint_iff_inter_eq_empty.mp h]
  obtain ⟨x,hx,hg'⟩ := not_disjoint_iff.mp h
  rw [ite_eq_left (show ¬ Disjoint X g from h)]
  change ∑ j ∈ g, u j ≤ _
  calc
    _ = ∑ _ ∈ g, u x := sum_congr rfl fun y hy => hu g hg y hy x hg'
    _ = (g.card : ℝ) * u x := by simp
    _ ≤ (L : ℝ) * ∑ j ∈ X ∩ g, u j := by
      apply mul_le_mul _ _ (hu0 _) (Nat.cast_nonneg _)
      · exact_mod_cast (p.sizes g hg).2
      exact single_le_sum (f := u) (fun j _ => hu0 j) (mem_inter.mpr ⟨hx,hg'⟩)

end Division

end ChainRecovery
