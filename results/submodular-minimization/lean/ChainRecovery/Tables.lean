module

public import ChainRecovery.Core

/-!
# Three-valued submodular tables indexed by matchings
-/

@[expose] public section
noncomputable section

open Finset

namespace ChainRecovery

variable {n : ℕ}

namespace Hard

abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Placement (n : ℕ) := Finset (Edge n)

def bottom (n : ℕ) : Row n :=
  if h : 0 < n then Iio (⟨n/2, by omega⟩ : Fin n) else ∅

theorem bottom_card (n : ℕ) : (bottom n).card = n/2 := by
  unfold bottom
  split
  · rw [Fin.card_Iio]
  · simp
    omega

theorem bottom_mem (j : Fin n) : j ∈ bottom n ↔ j.val < n/2 := by
  have h := j.isLt
  rw [bottom, dite_eq_left (show 0 < n by omega), mem_Iio]
  rfl

def board (B : Row n) : Placement n := (univ \ B) ×ˢ B

theorem mem_board {B : Row n} {e : Edge n} : e ∈ board B ↔ e.1 ∉ B ∧ e.2 ∈ B := by
  simp [board]

structure Matching (B : Row n) (M : Placement n) : Prop where
  inside : M ⊆ board B
  separate : ∀ e ∈ M, ∀ d ∈ M, e.1 = d.1 ∨ e.2 = d.2 → e = d

variable {B S T : Row n} {M : Placement n} {e d : Edge n}

def mark (B : Row n) (e : Edge n) := insert e.1 (B.erase e.2)

theorem extra_mark (h : e ∈ board B) : mark B e \ B = {e.1} := by
  obtain ⟨ha,_⟩ := mem_board.mp h
  ext x
  by_cases hx : x = e.1
  · subst x
    simp [mark,ha]
  simp [mark,hx]

theorem absent_mark (h : e ∈ board B) : B \ mark B e = {e.2} := by
  obtain ⟨ha,hb⟩ := mem_board.mp h
  have hne : e.2 ≠ e.1 := fun h => ha (h ▸ hb)
  ext x
  by_cases hx : x = e.2
  · subst x
    simp [mark,hb,hne]
  simp [mark,hx]
  tauto

theorem mark_inj (he : e ∈ board B) (hd : d ∈ board B) (h : mark B e = mark B d) :
    e = d := by
  apply Prod.ext
  · have hh := extra_mark he
    rw [h, extra_mark hd] at hh
    simpa using hh.symm
  · have hh := absent_mark he
    rw [h, absent_mark hd] at hh
    simpa using hh.symm

def base (B S : Row n) := min (S \ B).card (min (B \ S).card 2)

def score (B : Row n) (M : Placement n) (S : Row n) : ℕ :=
  if S ∈ M.image (mark B) then 0 else base B S

def table (B : Row n) (M : Placement n) : Table n := fun S => score B M S

theorem score_le (B : Row n) (M : Placement n) (S : Row n) : score B M S ≤ base B S := by
  unfold score
  split <;> omega

theorem score_mark (B : Row n) (he : e ∈ M) : score B M (mark B e) = 0 := by
  simp [score,mem_image_of_mem (mark B) he]

theorem score_zero (hc : S ⊆ B ∨ B ⊆ S) : score B M S = 0 := by
  have h := score_le B M S
  rcases hc with hc|hc <;> simpa [base, sdiff_eq_empty_iff_subset.mpr hc] using h

theorem base_mark (h : e ∈ board B) : base B (mark B e) = 1 := by
  simp [base,extra_mark h,absent_mark h]

theorem table_mark (hM : Matching B M) (he : e ∈ board B) :
    table B M (mark B e) = if e ∈ M then 0 else 1 := by
  have hh : mark B e ∈ M.image (mark B) ↔ e ∈ M := by
    constructor
    · intro h
      obtain ⟨d,hd,hd'⟩ := mem_image.mp h
      exact mark_inj (hM.inside hd) he hd' ▸ hd
    exact mem_image_of_mem _
  simp [table,score,hh,base_mark he]

private theorem card_identities (B S T : Row n) :
    ((S ∩ T) \ B).card + ((S ∪ T) \ B).card = (S \ B).card + (T \ B).card ∧
    (B \ (S ∩ T)).card + (B \ (S ∪ T)).card = (B \ S).card + (B \ T).card := by
  have hx : (S ∩ T) \ B = (S \ B) ∩ (T \ B) := by ext; simp; tauto
  have hy : B \ (S ∩ T) = (B \ S) ∪ (B \ T) := by ext; simp; tauto
  rw [hx,hy,union_sdiff_distrib,sdiff_union_distrib,add_comm (_ ∩ _ : Row n).card]
  exact ⟨card_union_add_card_inter _ _,card_union_add_card_inter _ _⟩

private theorem base_submod (B S T : Row n) :
    base B (S ∩ T) + base B (S ∪ T) ≤ base B S + base B T := by
  obtain ⟨hx,hy⟩ := card_identities B S T
  have h₁ := card_le_card (sdiff_subset_sdiff_left B (inter_subset_left (s₁:=S) (s₂:=T)))
  have h₂ := card_le_card (sdiff_subset_sdiff_left B (inter_subset_right (s₁:=S) (s₂:=T)))
  have h₃ := card_le_card (sdiff_subset_sdiff_right B (subset_union_left (s₁:=S) (s₂:=T)))
  have h₄ := card_le_card (sdiff_subset_sdiff_right B (subset_union_right (s₁:=S) (s₂:=T)))
  unfold base
  omega

private theorem same_counts (h : S ⊆ T)
    (hx : (T \ B).card ≤ (S \ B).card) (hy : (B \ S).card ≤ (B \ T).card) :
    S = T := by
  have h₁ := eq_of_subset_of_card_le (sdiff_subset_sdiff_left B h) hx
  have h₂ := eq_of_subset_of_card_le (sdiff_subset_sdiff_right B h) hy
  refine Subset.antisymm h ?_
  intro x hxt
  by_cases hx : x ∈ B
  · by_contra hn
    have hh := mem_sdiff.mpr ⟨hx,hn⟩
    rw [← h₂] at hh
    exact (mem_sdiff.mp hh).2 hxt
  have hh := mem_sdiff.mpr ⟨hxt,hx⟩
  rw [← h₁] at hh
  exact (mem_sdiff.mp hh).1

/-- A lowered set has one extra and one absent element. Strictness at both
ends of a comparable pair pays for the lowered value directly. -/
private theorem one_lowered (B : Row n) (M : Placement n) (S T : Row n)
    (hx : (S \ B).card = 1) (hy : (B \ S).card = 1) (hs : score B M S = 0) :
    score B M (S ∩ T) + score B M (S ∪ T) ≤ base B T := by
  have hi : S ∩ T ⊆ S := inter_subset_left
  have hu : S ⊆ S ∪ T := subset_union_left
  have hxi := card_le_card (sdiff_subset_sdiff_left B hi)
  have hyi := card_le_card (sdiff_subset_sdiff_right B hi)
  have hxu := card_le_card (sdiff_subset_sdiff_left B hu)
  have hyu := card_le_card (sdiff_subset_sdiff_right B hu)
  have h₁ := score_le B M (S ∩ T)
  have h₂ := score_le B M (S ∪ T)
  unfold base at h₁ h₂
  have h₃ : score B M (S ∩ T) < (B \ (S ∩ T)).card := by
    by_contra! h
    have he := same_counts (B:=B) hi (by omega) (by omega)
    rw [he,hs,hy] at h
    omega
  have h₄ : score B M (S ∪ T) < ((S ∪ T) \ B).card := by
    by_contra! h
    have he := same_counts (B:=B) hu (by omega) (by omega)
    rw [← he,hs,hx] at h
    omega
  obtain ⟨h₅,h₆⟩ := card_identities B S T
  unfold base
  omega

private theorem two_lowered (hM : Matching B M) (he : e ∈ M) (hd : d ∈ M) :
    score B M (mark B e ∩ mark B d) + score B M (mark B e ∪ mark B d) = 0 := by
  by_cases h : e = d
  · subst d
    simp [score_mark B he]
  have hi : mark B e ∩ mark B d ⊆ B := by
    intro x hx
    by_contra hn
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
    have ha := mem_sdiff.mpr ⟨h₁,hn⟩
    have hb := mem_sdiff.mpr ⟨h₂,hn⟩
    rw [extra_mark (hM.inside he), mem_singleton] at ha
    rw [extra_mark (hM.inside hd), mem_singleton] at hb
    exact h (hM.separate e he d hd (.inl (ha.symm.trans hb)))
  have hu : B ⊆ mark B e ∪ mark B d := by
    intro x hx
    by_contra hn
    have ha := mem_sdiff.mpr ⟨hx,fun h => hn (mem_union_left _ h)⟩
    have hb := mem_sdiff.mpr ⟨hx,fun h => hn (mem_union_right _ h)⟩
    rw [absent_mark (hM.inside he), mem_singleton] at ha
    rw [absent_mark (hM.inside hd), mem_singleton] at hb
    exact h (hM.separate e he d hd (.inr (ha.symm.trans hb)))
  rw [score_zero (.inl hi),score_zero (.inr hu),add_zero]

theorem score_submod (hM : Matching B M) (S T : Row n) :
    score B M (S ∩ T) + score B M (S ∪ T) ≤ score B M S + score B M T := by
  by_cases hs : S ∈ M.image (mark B)
  · obtain ⟨e,he,rfl⟩ := mem_image.mp hs
    by_cases ht : T ∈ M.image (mark B)
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp ht
      rw [two_lowered hM he hd]
      exact Nat.zero_le _
    rw [score_mark B he,zero_add,show score B M T = base B T by simp [score,ht]]
    exact one_lowered B M _ _ (by rw [extra_mark (hM.inside he),card_singleton])
      (by rw [absent_mark (hM.inside he),card_singleton]) (score_mark B he)
  rw [show score B M S = base B S by simp [score,hs]]
  by_cases ht : T ∈ M.image (mark B)
  · obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    rw [score_mark B he,add_zero,inter_comm,union_comm]
    exact one_lowered B M _ _ (by rw [extra_mark (hM.inside he),card_singleton])
      (by rw [absent_mark (hM.inside he),card_singleton]) (score_mark B he)
  rw [show score B M T = base B T by simp [score,ht]]
  exact (Nat.add_le_add (score_le _ _ _) (score_le _ _ _)).trans (base_submod B S T)

theorem legal (hM : Matching (bottom n) M) : Legal (table (bottom n) M) := by
  have hm (S : Row n) (hs : S ⊆ bottom n ∨ bottom n ⊆ S) :
      IsMin (table (bottom n) M) S := by
    intro T
    simp only [table,score_zero hs,Nat.cast_zero]
    exact Nat.cast_nonneg _
  refine ⟨?_, hm ∅ (.inl (empty_subset _)), ?_⟩
  · intro A B
    unfold table
    exact_mod_cast score_submod hM A B
  intro i
  apply hm
  by_cases hi : i.val < n/2
  · exact .inl (fun j hj => (bottom_mem j).mpr (lt_of_le_of_lt (show j ≤ i from mem_Iic.mp hj) hi))
  · exact .inr (fun j hj => mem_Iic.mpr (show j.val ≤ i.val from
      ((bottom_mem j).mp hj).le.trans (le_of_not_gt hi)))

end Hard

end ChainRecovery
