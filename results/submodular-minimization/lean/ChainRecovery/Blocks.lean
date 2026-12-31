module

public import ChainRecovery.Upper
public import ChainRecovery.Transcripts

/-!
# Compression along an arbitrary supplied inclusion-maximal chain
-/

@[expose] public section
noncomputable section

open Finset

namespace ChainRecovery

variable {n : ℕ}

variable {k : ℕ} {α : Type}

/-- A supplied list of k + 1 nested sets. Repetitions are harmless. -/
structure Chain (n k : ℕ) where
  sets : Fin (k+1) → Row n
  inc : Monotone sets

namespace Chain

/-- Inclusion-maximality among chains of minimizers. No endpoint or
indivisibility assumption is built in. -/
structure Maximal (D : Chain n k) (f : Table n) : Prop where
  submod : Submodular f
  member : ∀ j, IsMin f (D.sets j)
  maximal : ∀ S, IsMin f S → (∀ j, S ⊆ D.sets j ∨ D.sets j ⊆ S) →
    ∃ j, D.sets j = S

variable (D : Chain n k)

def block (i : Fin k) := D.sets i.succ \ D.sets i.castSucc

def expand (I : Row k) : Row n := D.sets 0 ∪ I.biUnion D.block

def project (S : Row n) : Row k := univ.filter fun i => D.block i ⊆ S

def compress (f : Table n) : Table k := fun I => f (D.expand I)

theorem mem_expand {I : Row k} {x : Fin n} :
    x ∈ D.expand I ↔ x ∈ D.sets 0 ∨ ∃ i ∈ I, x ∈ D.block i := by
  rw [expand,mem_union,mem_biUnion]

theorem unique_block {i j : Fin k} {x : Fin n} (hi : x ∈ D.block i) (hj : x ∈ D.block j) :
    i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((mem_sdiff.mp hj).2 (D.inc
      (show i.succ ≤ j.castSucc from h) (mem_sdiff.mp hi).1))
  · exact h
  exact False.elim ((mem_sdiff.mp hi).2 (D.inc
    (show j.succ ≤ i.castSucc from h) (mem_sdiff.mp hj).1))

theorem expand_union (I J : Row k) :
    D.expand (I ∪ J) = D.expand I ∪ D.expand J := by
  ext x
  simp only [mem_union,mem_expand]
  constructor
  · rintro (hx|⟨i,hi,hx⟩)
    · exact .inl (.inl hx)
    rcases hi with hi|hi
    · exact .inl (.inr ⟨i,hi,hx⟩)
    exact .inr (.inr ⟨i,hi,hx⟩)
  rintro ((hx|⟨i,hi,hx⟩)|(hx|⟨i,hi,hx⟩))
  · exact .inl hx
  · exact .inr ⟨i,.inl hi,hx⟩
  · exact .inl hx
  exact .inr ⟨i,.inr hi,hx⟩

theorem expand_inter (I J : Row k) :
    D.expand (I ∩ J) = D.expand I ∩ D.expand J := by
  ext x
  simp only [mem_inter,mem_expand]
  constructor
  · rintro (hx|⟨i,⟨hi,hj⟩,hx⟩)
    · exact ⟨.inl hx,.inl hx⟩
    exact ⟨.inr ⟨i,hi,hx⟩,.inr ⟨i,hj,hx⟩⟩
  rintro ⟨hx|⟨i,hi,hx⟩,hy|⟨j,hj,hy⟩⟩
  · exact .inl hx
  · exact .inl hx
  · exact .inl hy
  have he := D.unique_block hx hy
  subst j
  exact .inr ⟨i,⟨hi,hj⟩,hx⟩

def before (j : Fin (k+1)) : Row k := univ.filter fun i => i.val < j.val

theorem expand_before (j : Fin (k+1)) : D.expand (before j) = D.sets j := by
  induction j using Fin.induction with
  | zero => simp [expand,before]
  | succ i ih =>
    have he : before i.succ = insert i (before i.castSucc) := by
      ext a
      simp [before]
      omega
    rw [he,expand,biUnion_insert,union_left_comm,← expand,ih,block]
    exact sdiff_union_of_subset (D.inc Fin.castSucc_lt_succ.le)

theorem expand_top : D.expand univ = D.sets (Fin.last k) := by
  have he : before (Fin.last k) = univ := by
    ext i
    simp [before]
  rw [← he, expand_before]

theorem expand_prefix (i : Fin k) : D.expand (Iic i) = D.sets i.succ := by
  have he : before i.succ = Iic i := by
    ext j
    simp [before]
  rw [← he,expand_before]

variable {D} {f : Table n}

namespace Maximal

theorem bottom (h : D.Maximal f) {S : Row n} (hs : IsMin f S) : D.sets 0 ⊆ S := by
  have hi := (IsMin.inter_union h.submod (h.member 0) hs).1
  obtain ⟨j,hj⟩ := h.maximal _ hi (fun i =>
    .inl (inter_subset_left.trans (D.inc (Fin.zero_le i))))
  exact (D.inc (Fin.zero_le j)).trans (hj.symm ▸ inter_subset_right)

theorem top (h : D.Maximal f) {S : Row n} (hs : IsMin f S) : S ⊆ D.sets (Fin.last k) := by
  have hu := (IsMin.inter_union h.submod hs (h.member (Fin.last k))).2
  obtain ⟨j,hj⟩ := h.maximal _ hu (fun i =>
    .inr ((D.inc (Fin.le_last i)).trans subset_union_right))
  exact (show S ⊆ D.sets j by rw [hj]; exact subset_union_left).trans (D.inc (Fin.le_last j))

theorem covers (h : D.Maximal f) (i : Fin k) {S : Row n} (hs : IsMin f S)
    (hl : D.sets i.castSucc ⊆ S) (hr : S ⊆ D.sets i.succ) :
    S = D.sets i.castSucc ∨ S = D.sets i.succ := by
  have comp (j : Fin (k+1)) : S ⊆ D.sets j ∨ D.sets j ⊆ S := by
    by_cases hj : j ≤ i.castSucc
    · exact .inr ((D.inc hj).trans hl)
    exact .inl (hr.trans (D.inc (show i.succ ≤ j from lt_of_not_ge hj)))
  obtain ⟨j,rfl⟩ := h.maximal _ hs comp
  by_cases hj : j ≤ i.castSucc
  · exact .inl (Subset.antisymm (D.inc hj) hl)
  exact .inr (Subset.antisymm hr (D.inc (show i.succ ≤ j from lt_of_not_ge hj)))

/-- A split block would insert a new minimizing set strictly between two
consecutive supplied sets. -/
theorem whole (h : D.Maximal f) {S : Row n} (hs : IsMin f S)
    {i : Fin k} {x : Fin n} (hx : x ∈ D.block i) (hxs : x ∈ S) :
    D.block i ⊆ S := by
  let Y := D.sets i.castSucc ∪ (S ∩ D.sets i.succ)
  have hm : IsMin f Y := (IsMin.inter_union h.submod (h.member _)
    (IsMin.inter_union h.submod hs (h.member _)).1).2
  have hc := h.covers i hm subset_union_left
    (union_subset (D.inc Fin.castSucc_lt_succ.le) inter_subset_right)
  rcases hc with he|he
  · have hy : x ∈ Y := mem_union_right _ (mem_inter.mpr ⟨hxs,(mem_sdiff.mp hx).1⟩)
    exact False.elim ((mem_sdiff.mp hx).2 (he ▸ hy))
  intro y hy
  have hy' : y ∈ Y := he.symm ▸ (mem_sdiff.mp hy).1
  exact (mem_inter.mp ((mem_union.mp hy').resolve_left (mem_sdiff.mp hy).2)).1

theorem reconstruct (h : D.Maximal f) {S : Row n} (hs : IsMin f S) :
    D.expand (D.project S) = S := by
  ext x
  rw [D.mem_expand]
  constructor
  · rintro (hx|⟨i,hi,hx⟩)
    · exact h.bottom hs hx
    exact (mem_filter.mp hi).2 hx
  intro hx
  have ht := h.top hs hx
  rw [← D.expand_top,D.mem_expand] at ht
  rcases ht with ht|⟨i,_,hi⟩
  · exact .inl ht
  exact .inr ⟨i,mem_filter.mpr ⟨mem_univ _,h.whole hs hi hx⟩,hi⟩

theorem legal (h : D.Maximal f) : Legal (D.compress f) := by
  refine ⟨?_,?_,?_⟩
  · intro A B
    unfold compress
    rw [expand_inter,expand_union]
    exact h.submod _ _
  · intro A
    simpa [compress,expand] using h.member 0 (D.expand A)
  intro i A
  rw [compress,D.expand_prefix]
  exact h.member i.succ _

theorem min_expanded (h : D.Maximal f) (I : Row k) :
    IsMin f (D.expand I) ↔ IsMin (D.compress f) I := by
  constructor
  · exact fun hm J => hm _
  intro hm S
  have he : D.expand ∅ = D.sets 0 := by simp [expand]
  have hh : f (D.expand I) ≤ f (D.expand ∅) := hm ∅
  rw [he] at hh
  exact hh.trans (h.member 0 S)

end Maximal

variable (D)

def decode (G : Matrix k) (S : Row n) : Prop :=
  D.expand (D.project S) = S ∧ Closed G (D.project S)

/-- Replace each query on a set of blocks by exactly one original query. -/
def lift : Tree k α → Tree n α
  | .done a => .done a
  | .ask I g => .ask (D.expand I) (fun v => lift (g v))

theorem lift_output (T : Tree k α) :
    (D.lift T).output f = T.output (D.compress f) := by
  induction T with
  | done => rfl
  | ask I g ih => exact ih _

theorem lift_cost (T : Tree k α) : (D.lift T).cost f = T.cost (D.compress f) := by
  induction T with
  | done => rfl
  | ask I g ih => exact congrArg Nat.succ (ih _)

theorem lift_correct (h : D.Maximal f) (T : Tree k (Matrix k))
    (hc : Correct T (D.compress f)) : Exact D.decode (D.lift T) f := by
  intro S
  rw [decode,lift_output,← hc,← h.min_expanded]
  constructor
  · intro hs
    exact ⟨h.reconstruct hs,by rwa [h.reconstruct hs]⟩
  rintro ⟨he,hm⟩
  rwa [he] at hm

end Chain

theorem upper_blocks :
    ∃ T : (k n : ℕ) → Chain n k → Tree n (Matrix k),
      (∀ k n (D : Chain n k) (f : Table n), D.Maximal f → Exact D.decode (T k n D) f) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K,
        ∀ n (D : Chain n k) (f : Table n), D.Maximal f →
          ((T k n D).cost f : ℝ) ≤ (1/4+ε)*(k:ℝ)^2 := by
  obtain ⟨T,hT,hc⟩ := upper
  refine ⟨fun k _ D => D.lift (T k),?_,?_⟩
  · exact fun k _ D f h => D.lift_correct h _ (hT k _ h.legal)
  intro ε he
  obtain ⟨K,hK⟩ := hc ε he
  refine ⟨K,?_⟩
  intro k hk n D f h
  rw [D.lift_cost]
  exact hK k hk _ h.legal

end ChainRecovery
