module

public import ChainRecovery.Counting

/-!
# How many matchings a tree can recover within a query budget
-/

@[expose] public section
noncomputable section

open Finset

namespace ChainRecovery

variable {n : ℕ}

variable {α : Type}

/-- Any output type is allowed. Its decoder determines membership in the
reported family. Correctness quantifies over every subset. -/
def Exact (read : α → Row n → Prop) (T : Tree n α) (f : Table n) :=
  ∀ S, IsMin f S ↔ read (T.output f) S

namespace Hard

variable {B : Row n} {M D K : Placement n} {e : Edge n}

theorem min_mark (hM : Matching B M) (he : e ∈ board B) :
    IsMin (table B M) (mark B e) ↔ e ∈ M := by
  constructor
  · intro h
    have hz := h ∅
    rw [table_mark hM he] at hz
    have h0 : table B M ∅ = 0 := by simp [table,score_zero (.inl (empty_subset B))]
    by_contra hn
    norm_num [hn,h0] at hz
  · intro h S
    rw [table_mark hM he,ite_eq_left h]
    exact Nat.cast_nonneg _

theorem output_unique {read : α → Row n → Prop} {T : Tree n α}
    (hM : Matching B M) (hD : Matching B D)
    (ho : T.output (table B M) = T.output (table B D))
    (hm : Exact read T (table B M)) (hd : Exact read T (table B D)) : M = D := by
  ext e
  by_cases he : e ∈ board B
  · rw [← min_mark hM he, ← min_mark hD he, hm, hd, ho]
  exact iff_of_false (fun h => he (hM.inside h)) (fun h => he (hD.inside h))

theorem fixed_reply (hM : Matching B M) {S : Row n}
    (h : ¬∃ e ∈ board B, mark B e = S) :
    table B M S = (base B S : ℝ) := by
  have hn : S ∉ M.image (mark B) := by
    intro hh
    obtain ⟨e,he,hs⟩ := mem_image.mp hh
    exact h ⟨e,hM.inside he,hs⟩
  simp [table,score,hn]

/-- Number of binary transcripts with at most t positive bits among q positions. -/
def words : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _+1, 0 => 1
  | q+1, t+1 => words q t + words q (t+1)

theorem words_pos (q t : ℕ) : 1 ≤ words q t := by
  induction q generalizing t with
  | zero => simp [words]
  | succ q ih =>
    cases t with
    | zero => simp [words]
    | succ t => exact (ih t).trans (Nat.le_add_right _ _)

theorem words_mono (q t : ℕ) : words q t ≤ words (q+1) t := by
  cases t with
  | zero => cases q <;> simp [words]
  | succ t => exact Nat.le_add_left _ _

theorem words_choose (q t : ℕ) : words q t ≤ (q+t).choose t := by
  induction q generalizing t with
  | zero => simp [words]
  | succ q ih =>
    cases t with
    | zero => simp [words]
    | succ t =>
      rw [words,show q+1+(t+1) = (q+(t+1))+1 by omega,Nat.choose_succ_succ']
      exact Nat.add_le_add ((ih t).trans (Nat.choose_le_choose _ (by omega))) (ih _)

theorem words_sum (q t : ℕ) : words q t = ∑ r ∈ range (t+1), q.choose r := by
  induction q generalizing t with
  | zero =>
    rw [words,sum_range_succ']
    simp [Nat.choose_eq_zero_of_lt]
  | succ q ih =>
    cases t with
    | zero => simp [words]
    | succ t =>
      rw [words,ih t,ih (t+1),sum_range_succ' (fun r => (q+1).choose r)]
      simp only [Nat.choose_succ_succ', sum_add_distrib, Nat.choose_zero_right]
      rw [sum_range_succ' (fun r => q.choose r) (t+1), Nat.choose_zero_right]
      omega

/-- All tables in the set A were decoded correctly within q queries. The
matching K records positive answers taken earlier on the current path. -/
theorem transcripts (read : α → Row n → Prop)
    (T : Tree n α) (B : Row n) (A : Finset (Placement n)) (K : Placement n) (q t : ℕ)
    (hA : ∀ M ∈ A, Matching B M ∧ K ⊆ M ∧ (M \ K).card ≤ t ∧
      Exact read T (table B M) ∧ T.cost (table B M) ≤ q) :
    A.card ≤ words q t := by
  induction q generalizing A K T t with
  | zero =>
    refine card_le_one.mpr ?_
    intro M hm D hd
    obtain ⟨hM,_,_,h₁,hq⟩ := hA M hm
    obtain ⟨hD,_,_,h₂,_⟩ := hA D hd
    apply output_unique hM hD _ h₁ h₂
    cases T with
    | done => rfl
    | ask => simp [Tree.cost] at hq
  | succ q ih =>
    cases T with
    | done a =>
      refine le_trans (card_le_one.mpr ?_) (words_pos _ _)
      intro M hm D hd
      obtain ⟨hM,_,_,h₁,_⟩ := hA M hm
      obtain ⟨hD,_,_,h₂,_⟩ := hA D hd
      exact output_unique hM hD rfl h₁ h₂
    | ask S g =>
      have step (M : Placement n) (h : M ∈ A) (a : ℝ) (ha : table B M S = a) :
          Exact read (g a) (table B M) ∧ (g a).cost (table B M) ≤ q := by
        obtain ⟨_,_,_,ho,hc⟩ := hA M h
        subst a
        exact ⟨ho,Nat.le_of_succ_le_succ hc⟩
      have same (a : ℝ) (ha : ∀ M ∈ A, table B M S = a) : A.card ≤ words (q+1) t := by
        refine (ih (g a) A K t ?_).trans (words_mono _ _)
        intro M h
        obtain ⟨hM,hk,ht,_⟩ := hA M h
        exact ⟨hM,hk,ht,step M h a (ha M h)⟩
      by_cases hs : ∃ e ∈ board B, mark B e = S
      · obtain ⟨e,he,rfl⟩ := hs
        by_cases hk : e ∈ K
        · refine same 0 ?_
          intro M h
          obtain ⟨hM,hk',_⟩ := hA M h
          rw [table_mark hM he,ite_eq_left (hk' hk)]
        cases t with
        | zero =>
          refine same 1 ?_
          intro M h
          obtain ⟨hM,_,ht,_⟩ := hA M h
          have hn : e ∉ M := by
            intro hm
            have hh : 0 < (M \ K).card := card_pos.mpr ⟨e,mem_sdiff.mpr ⟨hm,hk⟩⟩
            omega
          rw [table_mark hM he,ite_eq_right hn]
        | succ t =>
          rw [words, ← card_filter_add_card_filter_not (s:=A) (fun M => e ∈ M)]
          apply Nat.add_le_add
          · refine ih (g 0) _ (insert e K) t ?_
            intro M h
            obtain ⟨hm,hem⟩ := mem_filter.mp h
            obtain ⟨hM,hk',ht,_⟩ := hA M hm
            refine ⟨hM,insert_subset hem hk',?_,step M hm 0 ?_⟩
            · rw [sdiff_insert,card_erase_of_mem (mem_sdiff.mpr ⟨hem,hk⟩)]
              omega
            rw [table_mark hM he,ite_eq_left hem]
          · refine ih (g 1) _ K (t+1) ?_
            intro M h
            obtain ⟨hm,hem⟩ := mem_filter.mp h
            obtain ⟨hM,hk',ht,_⟩ := hA M hm
            refine ⟨hM,hk',ht,step M hm 1 ?_⟩
            rw [table_mark hM he,ite_eq_right hem]
      exact same (base B S) (fun M h => fixed_reply (hA M h).1 hs)

end Hard

end ChainRecovery
