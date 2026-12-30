module

public import ChainRecovery.Lower

/-!
# A lower bound on expected cost, with no cap on any run
-/

@[expose] public section
noncomputable section

open Finset

namespace ChainRecovery

variable {n : ℕ}

variable {Ω α : Type}

namespace Hard

def alternatives (B : Row n) : Finset (Placement n) :=
  insert ∅ ((board B).image fun e => {e})

theorem alternatives_card (n : ℕ) :
    (alternatives (bottom n)).card = (n - n/2)*(n/2) + 1 := by
  have hi : Set.InjOn (fun e : Edge n => ({e} : Placement n)) ↑(board (bottom n)) := by
    intro e _ d _ h
    simpa using h
  have hn : (∅ : Placement n) ∉ ((board (bottom n)).image fun e => {e}) := by simp
  rw [alternatives,card_insert_of_notMem hn,card_image_iff.mpr hi,board,card_product,
    card_sdiff_of_subset (subset_univ _),card_fin,bottom_card]

theorem mem_alternatives {B : Row n} {M : Placement n} (h : M ∈ alternatives B) :
    Matching B M ∧ M.card ≤ 1 := by
  rcases mem_insert.mp h with rfl|h
  · exact ⟨empty_matching B,by simp⟩
  obtain ⟨e,he,rfl⟩ := mem_image.mp h
  exact ⟨singleton_matching he,by simp⟩

theorem empty_path (read : α → Row n → Prop) (B : Row n) (T : Tree n α)
    (A : Finset (Placement n))
    (h : ∀ M ∈ A, M ∈ alternatives B ∧ Exact read T (table B M)) :
    A.card ≤ T.cost (table B ∅) + 1 := by
  induction T generalizing A with
  | done a =>
    apply card_le_one.mpr
    intro M hm D hd
    exact output_unique (mem_alternatives (h M hm).1).1 (mem_alternatives (h D hd).1).1
      rfl (h M hm).2 (h D hd).2
  | ask S g ih =>
    let Z := A.filter fun M => table B M S = table B ∅ S
    let H := A.filter fun M => table B M S ≠ table B ∅ S
    have hz : Z.card ≤ (g (table B ∅ S)).cost (table B ∅) + 1 := by
      apply ih
      intro M hm
      obtain ⟨hm,he⟩ := mem_filter.mp hm
      obtain ⟨hM,ho⟩ := h M hm
      rw [← he]
      exact ⟨hM,ho⟩
    have hh : H.card ≤ 1 := by
      apply card_le_one.mpr
      intro M hm D hd
      obtain ⟨hm,he⟩ := mem_filter.mp hm
      obtain ⟨hd,hf⟩ := mem_filter.mp hd
      obtain ⟨hM,hc⟩ := mem_alternatives (h M hm).1
      obtain ⟨hD,hc'⟩ := mem_alternatives (h D hd).1
      by_cases hs : ∃ e ∈ board B, mark B e = S
      · obtain ⟨e,he',rfl⟩ := hs
        have h₁ : e ∈ M := by
          by_contra hn
          simp [table_mark hM he',table_mark (empty_matching B) he',hn] at he
        have h₂ : e ∈ D := by
          by_contra hn
          simp [table_mark hD he',table_mark (empty_matching B) he',hn] at hf
        exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr h₁)
          (by simpa using hc)).symm.trans
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr h₂) (by simpa using hc'))
      exact False.elim (he ((fixed_reply hM hs).trans (fixed_reply (empty_matching B) hs).symm))
    have ht : Z.card + H.card = A.card :=
      card_filter_add_card_filter_not (fun M => table B M S = table B ∅ S)
    rw [Tree.cost,← ht]
    exact Nat.add_le_add hz hh

end Hard

open scoped Classical

def success (read : α → Row n → Prop) (T : Ω → Tree n α) (f : Table n) (ω : Ω) : ℝ :=
  if Exact read (T ω) f then 1 else 0

/-- The same fixed instance witnesses the expected lower bound for every
algorithm. This counts all queries, whether or not the run was correct. -/
theorem expected_lower (P : Law Ω) (read : α → Row n → Prop)
    (T : Ω → Tree n α) (s : ℝ)
    (h : ∀ f : Table n, Ternary f →
      P.integrable (success read T f) ∧ s ≤ P.E (success read T f))
    (hc : ∀ f : Table n, Ternary f → P.integrable (fun ω => ((T ω).cost f : ℝ))) :
    s * ((pairs n : ℝ) + 1) - 1 ≤
      P.E (fun ω => ((T ω).cost (Hard.table (Hard.bottom n) ∅) : ℝ)) := by
  let b := Hard.bottom n
  let c := fun ω => ((T ω).cost (Hard.table b ∅) : ℝ)
  have hi : P.integrable c := hc _ (Hard.ternary (Hard.empty_matching b))
  obtain ⟨hg,he⟩ := P.add _ _ hi (P.const 1).1
  have hh : ∀ ω, (∑ M ∈ Hard.alternatives b, success read T (Hard.table b M) ω)
      ≤ c ω + 1 := by
    intro ω
    simp only [success,sum_boole,c]
    exact_mod_cast Hard.empty_path read b (T ω)
      ((Hard.alternatives b).filter fun M => Exact read (T ω) (Hard.table b M))
      (fun _ hm => mem_filter.mp hm)
  have ha := P.average (Hard.alternatives b)
    (fun M => success read T (Hard.table b M)) _ s
    (fun M hm => h _ (Hard.ternary (Hard.mem_alternatives hm).1)) hg hh
  unfold b at ha
  rw [Hard.alternatives_card,he,(P.const 1).2,Nat.cast_add,Nat.cast_one] at ha
  exact sub_le_iff_le_add.mpr ha

end ChainRecovery
