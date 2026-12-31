module

public import ChainRecovery.Planning

/-!
# A single adaptive tree for all legal value oracles
-/

@[expose] public section
noncomputable section

open Finset

namespace ChainRecovery

variable {n : ℕ}

open scoped Classical

variable (i : Fin n) (G : Matrix n) (m : ℝ)

/-- One query per bin, with no use of the unknown row in the query choices. -/
theorem bin_tree (bins : Finset (Row n)) :
    ∃ T : Tree n (Row n), ∀ f : Table n, Legal f → f ∅ = m →
    (∀ j < i, G j = truth f j) →
      T.output f = retained bins (truth f i) ∧ T.cost f = bins.card := by
  induction bins using Finset.induction_on with
  | empty =>
    exact ⟨.done ∅, fun _ _ _ _ => by simp [Tree.output, Tree.cost, retained]⟩
  | @insert g bins hg ih =>
    obtain ⟨T,hT⟩ := ih
    refine ⟨T.bind (fun U => .ask (groupSet i G g)
      (fun a => .done (if a = m then U else g ∪ U))), ?_⟩
    intro f hf hm hG
    obtain ⟨ho,hc⟩ := hT f hf hm hG
    have hh := hf.group_iff i G hG g
    rw [hm] at hh
    simp only [Tree.output_bind, Tree.cost_bind, Tree.output, Tree.cost, ho, hc,
      hh, card_insert_of_notMem hg, retained, filter_insert]
    by_cases hd : Disjoint (truth f i) g <;> simp [hd]

/-- Processing candidates from largest to smallest permits inference by transitivity. -/
def nextSingle (k : Fin n) (U : Row n) : Tree n (Row n) :=
  if ∃ j ∈ U, k ∈ G j then .done (insert k U)
  else .ask (groupSet i G {k}) (fun a => .done (if a = m then U else insert k U))

def Later (U x : Row n) : Prop := ∀ k ∈ U, ∀ j ∈ x, k < j → j ∈ U

theorem single_tree (U : Row n) :
    ∃ T : Tree n (Row n), ∀ f : Table n, Legal f → f ∅ = m →
    (∀ j < i, G j = truth f j) → Later U (truth f i) →
      T.output f = truth f i ∩ U ∧ T.cost f = (unresolved (truth f) i U).card := by
  refine Finset.strongInductionOn U ?_
  intro U ih
  rcases U.eq_empty_or_nonempty with rfl|hu
  · exact ⟨.done ∅, fun _ _ _ _ _ => by simp [Tree.output, Tree.cost, unresolved]⟩
  let k := U.min' hu
  have hk : k ∈ U := U.min'_mem hu
  obtain ⟨T,hT⟩ := ih _ (erase_ssubset hk)
  refine ⟨T.bind (nextSingle i G m k), ?_⟩
  intro f hf hm hG hU
  have hl : Later (U.erase k) (truth f i) := by
    intro a ha j hj haj
    have hau := (mem_erase.mp ha).2
    have hka : k ≤ a := U.min'_le a hau
    exact mem_erase.mpr ⟨(hka.trans_lt haj).ne',hU a hau j hj haj⟩
  obtain ⟨ho,hc⟩ := hT f hf hm hG hl
  rw [Tree.output_bind, Tree.cost_bind, ho, hc]
  have he : (∃ j ∈ truth f i ∩ U.erase k, k ∈ G j) ↔ ∃ j ∈ truth f i, k ∈ truth f j := by
    constructor
    · rintro ⟨j,hj,hkj⟩
      have h := (mem_inter.mp hj).1
      exact ⟨j,h,by rwa [hG j (truth_lt h)] at hkj⟩
    · rintro ⟨j,hj,hkj⟩
      have h := truth_lt hkj
      exact ⟨j,mem_inter.mpr ⟨hj,mem_erase.mpr ⟨h.ne',hU k hk j hj h⟩⟩,
        by rwa [hG j (truth_lt hj)]⟩
  have hp (h : k ∈ truth f i) :
      insert k (truth f i ∩ U.erase k) = truth f i ∩ U := by
    ext j
    by_cases hj : j = k
    · subst j
      simp [h,hk]
    simp [hj]
  have hn (h : k ∉ truth f i) : truth f i ∩ U.erase k = truth f i ∩ U := by
    ext j
    by_cases hj : j = k
    · subst j
      simp [h]
    simp [hj]
  have hc' : unresolved (truth f) i (U.erase k) = (unresolved (truth f) i U).erase k := by
    ext j
    simp [unresolved, and_assoc]
  simp only [hc', nextSingle, he]
  split
  · rename_i h
    obtain ⟨j,hj,hkj⟩ := h
    have hnot : k ∉ unresolved (truth f) i U := fun h => (mem_filter.mp h).2 j hj hkj
    rw [erase_eq_of_notMem hnot]
    exact ⟨hp (truth_trans hj hkj),rfl⟩
  · rename_i h
    have hmem : k ∈ unresolved (truth f) i U :=
      mem_filter.mpr ⟨hk, fun j hj hkj => h ⟨j,hj,hkj⟩⟩
    have hh := hf.group_iff i G hG {k}
    rw [hm, disjoint_singleton_right] at hh
    refine ⟨?_,card_erase_add_one hmem⟩
    simp only [Tree.output, hh]
    split
    · exact hn ‹_›
    · exact hp (not_not.mp ‹_›)

namespace Tuning

variable (t : Tuning)

theorem row_tree :
    ∃ T : Tree n (Row n), ∀ f : Table n, Legal f → f ∅ = m →
    (∀ j < i, G j = truth f j) →
      T.output f = truth f i ∧ T.cost f = t.rowCost (truth f) i := by
  obtain ⟨T,hT⟩ := bin_tree i G m (t.pool G i)
  choose V hV using single_tree i G m
  refine ⟨T.bind (fun Y => V (Y.filter fun k => k < i)),?_⟩
  intro f hf hm hG
  obtain ⟨ho,hc⟩ := hT f hf hm hG
  rw [t.pool_agree (truth f) G i hG] at ho hc
  change T.output f = t.seen (truth f) i at ho
  have hs : truth f i ⊆ (t.seen (truth f) i).filter (fun k => k < i) :=
    fun _ hj => mem_filter.mpr ⟨t.sub_seen (truth f) i hj,truth_lt hj⟩
  obtain ⟨ho',hc'⟩ := hV _ f hf hm hG (fun _ _ _ hj _ => hs hj)
  rw [Tree.output_bind, Tree.cost_bind, ho, hc, ho', hc', inter_eq_left.mpr hs]
  exact ⟨rfl,rfl⟩

def Initial (U : Row n) : Prop := ∀ i ∈ U, ∀ j < i, j ∈ U

theorem prefix_tree (U : Row n) (hU : Initial U) :
    ∃ T : Tree n (Matrix n), ∀ f : Table n, Legal f → f ∅ = m →
    (∀ i ∈ U, T.output f i = truth f i) ∧
      T.cost f = ∑ i ∈ U, t.rowCost (truth f) i := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|hu
    · exact ⟨.done (fun _ => ∅), fun _ _ _ => by simp [Tree.cost]⟩
    let x := U.max' hu
    have hx : x ∈ U := U.max'_mem hu
    have hu' : Initial (U.erase x) := by
      intro a ha j hj
      have hau := (mem_erase.mp ha).2
      exact mem_erase.mpr ⟨(hj.trans_le (U.le_max' a hau)).ne,hU a hau j hj⟩
    obtain ⟨T,hT⟩ := ih _ (erase_ssubset hx) hu'
    choose V hV using (fun G => t.row_tree x G m)
    refine ⟨T.bind (fun G => (V G).bind (fun r => .done (Function.update G x r))),?_⟩
    intro f hf hm
    obtain ⟨ho,hc⟩ := hT f hf hm
    obtain ⟨ho',hc'⟩ := hV (T.output f) f hf hm
      (fun j hj => ho j (mem_erase.mpr ⟨hj.ne,hU x hx j hj⟩))
    simp only [Tree.output_bind, Tree.cost_bind, Tree.output, Tree.cost, ho', hc', hc,
      Nat.add_zero, sum_erase_add _ _ hx, and_true]
    intro j hj
    by_cases h : j = x
    · subst j
      exact Function.update_self _ _ _
    rw [Function.update_of_ne h]
    exact ho j (mem_erase.mpr ⟨h,hj⟩)

/-- Upper bound when the common minimum is given. -/
theorem known_minimum (n : ℕ) (m : ℝ) :
    ∃ T : Tree n (Matrix n), ∀ f : Table n, Legal f → f ∅ = m →
      Correct T f ∧ (T.cost f : ℝ) ≤ t.bound n := by
  obtain ⟨T,hT⟩ := t.prefix_tree m (univ : Row n) (fun _ _ j _ => mem_univ j)
  refine ⟨T,?_⟩
  intro f hf hm
  obtain ⟨ho,hc⟩ := hT f hf hm
  have he : T.output f = truth f := funext fun i => ho i (mem_univ i)
  rw [Correct, he, hc]
  exact ⟨hf.min_iff, t.cost_bound (truth f)⟩

/-- One extra value query obtains the minimum. The same tree handles every legal input. -/
theorem solver (n : ℕ) :
    ∃ T : Tree n (Matrix n), ∀ f : Table n, Legal f →
      Correct T f ∧ (T.cost f : ℝ) ≤ t.bound n + 1 := by
  choose T hT using t.known_minimum n
  refine ⟨.ask ∅ T, ?_⟩
  intro f hf
  obtain ⟨ho,hc⟩ := hT (f ∅) f hf rfl
  exact ⟨ho, by simpa only [Tree.cost, Nat.cast_add, Nat.cast_one] using add_le_add_left hc 1⟩

end Tuning

end ChainRecovery
