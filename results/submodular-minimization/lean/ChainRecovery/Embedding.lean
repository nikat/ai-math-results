module

public import ChainRecovery.Blocks

/-!
# Embedding arbitrary prefix-chain instances into a prescribed strict chain
-/

@[expose] public section
noncomputable section

open Finset

namespace ChainRecovery

variable {n : ℕ}

namespace Chain

variable {k : ℕ} {α : Type} {D : Chain n k}

/-- One representative per step. This exists precisely when each block is nonempty. -/
structure Representatives (D : Chain n k) where
  index : Fin k → Fin n
  member : ∀ i, index i ∈ D.block i

def representatives (D : Chain n k) (h : ∀ i, (D.block i).Nonempty) :
    D.Representatives :=
  ⟨fun i => Classical.choose (h i),fun i => Classical.choose_spec (h i)⟩

def different (A B : Row n) (x : Fin n) : ℝ :=
  if x ∈ A ↔ x ∈ B then 0 else 1

private theorem hamming_sub (A B P Q : Row n) (x : Fin n) :
    different (A ∩ B) (P ∩ Q) x + different (A ∪ B) (P ∪ Q) x ≤
    different A P x + different B Q x := by
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
    by_cases hp : x ∈ P <;> by_cases hq : x ∈ Q <;>
    norm_num [different,ha,hb,hp,hq]

private theorem comparable_prefix (I : Row k) (h : ∀ i, I ⊆ Iic i ∨ Iic i ⊆ I) :
    ∃ j : Fin (k+1), before j = I := by
  rcases I.eq_empty_or_nonempty with rfl|hi
  · exact ⟨0,by simp [before]⟩
  let a := I.max' hi
  have ha := I.max'_mem hi
  refine ⟨a.succ,?_⟩
  ext i
  simp only [before,mem_filter,mem_univ,true_and,Fin.val_succ,Nat.lt_succ_iff]
  constructor
  · intro hle
    change i ≤ a at hle
    rcases hle.eq_or_lt with rfl|hlt
    · exact ha
    rcases h i with h'|h'
    · exact False.elim (hlt.not_ge (mem_Iic.mp (h' ha)))
    exact h' (mem_Iic.mpr le_rfl)
  exact fun h' => I.le_max' i h'

namespace Representatives

variable (r : D.Representatives)

def select (S : Row n) : Row k := univ.filter fun i => r.index i ∈ S

theorem mem_select {S : Row n} {i : Fin k} : i ∈ r.select S ↔ r.index i ∈ S := by
  simp [select]

theorem mono : Monotone r.select := by
  intro A B h i hi
  exact r.mem_select.mpr (h (r.mem_select.mp hi))

theorem select_expand (I : Row k) : r.select (D.expand I) = I := by
  ext i
  rw [r.mem_select,D.mem_expand]
  constructor
  · rintro (hx|⟨j,hj,hx⟩)
    · exact False.elim ((mem_sdiff.mp (r.member i)).2 (D.inc (Fin.zero_le _) hx))
    exact D.unique_block hx (r.member i) ▸ hj
  exact fun hi => .inr ⟨i,hi,r.member i⟩

theorem select_inter (A B : Row n) : r.select (A ∩ B) = r.select A ∩ r.select B := by
  ext i
  simp only [mem_inter,mem_select]

theorem select_union (A B : Row n) : r.select (A ∪ B) = r.select A ∪ r.select B := by
  ext i
  simp only [mem_union,mem_select]

/-- Distance from an arbitrary set to its canonical expansion. Every
coordinate of the expansion is either constant or a copy of a representative. -/
def penalty (S : Row n) : ℝ := ∑ x, different S (D.expand (r.select S)) x

theorem penalty_nn (S : Row n) : 0 ≤ r.penalty S :=
  sum_nonneg (fun x _ => by unfold different; split <;> norm_num)

theorem penalty_zero (S : Row n) : r.penalty S = 0 ↔ S = D.expand (r.select S) := by
  unfold penalty
  rw [sum_eq_zero_iff_of_nonneg (fun x _ => by unfold different; split <;> norm_num)]
  constructor
  · intro h
    ext x
    have hx := h x (mem_univ _)
    unfold different at hx
    split at hx
    · assumption
    norm_num at hx
  intro h x _
  simp only [different,ite_eq_left (show x ∈ S ↔ x ∈ D.expand (r.select S) from
    Iff.of_eq (congrArg (fun U => x ∈ U) h))]

theorem penalty_submod : Submodular r.penalty := by
  intro A B
  unfold penalty
  rw [r.select_inter,r.select_union,D.expand_inter,D.expand_union,
    ← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum (fun x _ => hamming_sub _ _ _ _ x)

def embed (g : Table k) : Table n := fun S => g (r.select S) + r.penalty S

theorem embed_expand (g : Table k) (I : Row k) : r.embed g (D.expand I) = g I := by
  have hp := (r.penalty_zero (D.expand I)).mpr (by rw [r.select_expand])
  rw [embed,hp,r.select_expand,add_zero]

theorem embed_submod {g : Table k} (hg : Submodular g) : Submodular (r.embed g) := by
  intro A B
  unfold embed
  rw [r.select_inter,r.select_union]
  linarith only [hg (r.select A) (r.select B),r.penalty_submod A B]

theorem min_embed (g : Table k) (I : Row k) :
    IsMin (r.embed g) (D.expand I) ↔ IsMin g I := by
  constructor
  · intro hm J
    have h := hm (D.expand J)
    rwa [r.embed_expand,r.embed_expand] at h
  intro hm S
  rw [r.embed_expand,embed]
  exact (hm _).trans (le_add_of_nonneg_right (r.penalty_nn S))

theorem embed_canonical {g : Table k} (S : Row n) (hm : IsMin (r.embed g) S) :
    S = D.expand (r.select S) := by
  have h := hm (D.expand (r.select S))
  rw [r.embed_expand,embed] at h
  exact (r.penalty_zero S).mp (by linarith only [h,r.penalty_nn S])

theorem embed_maximal {g : Table k} (hg : Legal g) : D.Maximal (r.embed g) := by
  refine ⟨r.embed_submod hg.submod,?_,?_⟩
  · intro j
    cases j using Fin.cases with
    | zero =>
      have he : D.sets 0 = D.expand ∅ := by simp [expand]
      rw [he]
      exact (r.min_embed _ _).mpr hg.empty
    | succ i =>
      rw [← D.expand_prefix]
      exact (r.min_embed _ _).mpr (hg.atPrefix i)
  intro S hs hS
  have hc (i : Fin k) : r.select S ⊆ Iic i ∨ Iic i ⊆ r.select S := by
    have h := hS i.succ
    rw [← D.expand_prefix] at h
    have hh := h.imp (fun h' => r.mono h') (fun h' => r.mono h')
    rw [r.select_expand] at hh
    exact hh
  obtain ⟨j,hj⟩ := comparable_prefix _ hc
  exact ⟨j,by rw [← D.expand_before,hj,← r.embed_canonical S hs]⟩

/-- One compressed query gives the corresponding original reply by adding
a known quantity, independent of the oracle. -/
def simulate : Tree n α → Tree k α
  | .done a => .done a
  | .ask S h => .ask (r.select S) (fun v => simulate (h (v + r.penalty S)))

theorem simulate_output (T : Tree n α) (g : Table k) :
    (r.simulate T).output g = T.output (r.embed g) := by
  induction T with
  | done => rfl
  | ask S h ih => exact ih _

theorem simulate_cost (T : Tree n α) (g : Table k) :
    (r.simulate T).cost g = T.cost (r.embed g) := by
  induction T with
  | done => rfl
  | ask S h ih => exact congrArg Nat.succ (ih _)

/-- A decoder accepting a noncanonical set is wrong on every embedded input.
Giving it the empty family preserves the exact success event in the simulation. -/
def translate (read : α → Row n → Prop) (a : α) (I : Row k) :=
  (∀ S, read a S → S = D.expand (r.select S)) ∧ read a (D.expand I)

theorem simulate_exact (read : α → Row n → Prop) (T : Tree n α) {g : Table k}
    (hg : Legal g) :
    Exact (r.translate read) (r.simulate T) g ↔ Exact read T (r.embed g) := by
  simp only [Exact,translate,simulate_output]
  constructor
  · intro h S
    have hc := ((h ∅).mp hg.empty).1
    constructor
    · intro hs
      have he := r.embed_canonical S hs
      have hi : IsMin g (r.select S) := (r.min_embed g _).mp (by rwa [← he])
      have hh := ((h _).mp hi).2
      rwa [← he] at hh
    intro hs
    have he := hc S hs
    have hi : IsMin g (r.select S) := (h _).mpr ⟨hc,by rwa [← he]⟩
    rw [he]
    exact (r.min_embed g _).mpr hi
  intro h I
  rw [← r.min_embed g I,h]
  exact ⟨fun hi => ⟨fun S hs => r.embed_canonical S ((h _).mpr hs),hi⟩,And.right⟩

end Representatives

end Chain

end ChainRecovery
