import Std

/-!
Enumerate a ternary type by its available next colours. The input list is
a bag of letters. Each child removes one occurrence of its letter, even
when that letter has several occurrences. Missing colours have no subtree.
-/
namespace MSSC.Covering

private abbrev Letters := List (Fin 3)

private def branch (next : Letters → List Letters) (q : Letters) (c : Fin 3) :
    List Letters :=
  if c ∈ q then (next (q.erase c)).map (List.cons c) else []

private def grow : Nat → Letters → List Letters
  | 0, _ => [[]]
  | fuel+1, q =>
    branch (grow fuel) q 0 ++ branch (grow fuel) q 1 ++ branch (grow fuel) q 2

/-- All distinct orderings of the supplied colours, in lexicographic order. -/
def typeWords (q : List (Fin 3)) : List (List (Fin 3)) := grow q.length q

@[simp] theorem typeWords_nil : typeWords [] = [[]] := rfl

private theorem expand (q : Letters) (h : q ≠ []) :
    typeWords q =
      branch typeWords q 0 ++ branch typeWords q 1 ++ branch typeWords q 2 := by
  have step (c : Fin 3) : branch typeWords q c = branch (grow (q.length-1)) q c := by
    unfold branch
    split
    · rename_i hc
      rw [typeWords, List.length_erase_of_mem hc]
    · rfl
  rw [step, step, step]
  unfold typeWords
  have pos : 0 < q.length := List.length_pos_iff.mpr h
  conv => lhs; rw [show q.length = (q.length-1)+1 by omega]
  rfl

private theorem mem_branch {x q : Letters} {c : Fin 3} :
    x ∈ branch typeWords q c ↔
      c ∈ q ∧ ∃ y ∈ typeWords (q.erase c), c :: y = x := by
  by_cases h : c ∈ q <;> simp [branch, h]

theorem mem_typeWords {q x : List (Fin 3)} : x ∈ typeWords q ↔ x.Perm q := by
  by_cases h : q = []
  · simp [h]
  rw [expand q h, List.mem_append, List.mem_append]
  have sound (c : Fin 3) (hx : x ∈ branch typeWords q c) : x.Perm q := by
    obtain ⟨hc,y,hy,rfl⟩ := mem_branch.mp hx
    have small := List.length_erase_of_mem hc
    have pos := List.length_pos_iff.mpr h
    have perm := mem_typeWords.mp hy
    exact (List.Perm.cons c perm).trans (List.perm_cons_erase hc).symm
  constructor
  · rintro ((hx|hx)|hx)
    · exact sound 0 hx
    · exact sound 1 hx
    · exact sound 2 hx
  · intro eq
    cases x with
    | nil => exact (h (List.perm_nil.mp eq.symm)).elim
    | cons c y =>
      have hc := eq.mem_iff.mp (List.mem_cons_self (a := c))
      have small := List.length_erase_of_mem hc
      have pos := List.length_pos_iff.mpr h
      have tail := (eq.trans (List.perm_cons_erase hc)).cons_inv
      have child : y ∈ typeWords (q.erase c) := mem_typeWords.mpr tail
      have member := mem_branch.mpr ⟨hc,y,child,rfl⟩
      have split : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      rcases split with rfl|rfl|rfl
      · exact Or.inl (Or.inl member)
      · exact Or.inl (Or.inr member)
      · exact Or.inr member
termination_by q.length
decreasing_by all_goals omega

private theorem nodup_head (c : Fin 3) {xs : List Letters} (h : xs.Nodup) :
    (xs.map (List.cons c)).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_,ih rest⟩
    intro hx
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp hx
    exact absent ((List.cons.inj eq).2 ▸ hy)

private theorem separate {c d : Fin 3} (ne : c ≠ d) {q : Letters} :
    ∀ x ∈ branch typeWords q c, ∀ y ∈ branch typeWords q d, x ≠ y := by
  intro x hx y hy eq
  obtain ⟨_,_,_,rfl⟩ := mem_branch.mp hx
  obtain ⟨_,_,_,rfl⟩ := mem_branch.mp hy
  exact ne (List.cons.inj eq).1

theorem nodup_typeWords (q : List (Fin 3)) : (typeWords q).Nodup := by
  by_cases h : q = []
  · simp [h]
  have child (c : Fin 3) : (branch typeWords q c).Nodup := by
    unfold branch
    split
    · rename_i hc
      have small := List.length_erase_of_mem hc
      have pos := List.length_pos_iff.mpr h
      exact nodup_head c (nodup_typeWords (q.erase c))
    · simp
  rw [expand q h, List.nodup_append, List.nodup_append]
  refine ⟨⟨child 0,child 1,separate (by decide)⟩,child 2,?_⟩
  intro x hx
  rcases List.mem_append.mp hx with hx|hx
  · exact separate (by decide : (0 : Fin 3) ≠ 2) x hx
  · exact separate (by decide : (1 : Fin 3) ≠ 2) x hx
termination_by q.length
decreasing_by all_goals omega

theorem length_typeWords (q : List (Fin 3)) (h : q ≠ []) :
    (typeWords q).length =
      (if 0 ∈ q then (typeWords (q.erase 0)).length else 0) +
      (if 1 ∈ q then (typeWords (q.erase 1)).length else 0) +
      (if 2 ∈ q then (typeWords (q.erase 2)).length else 0) := by
  have count (c : Fin 3) : (branch typeWords q c).length =
      if c ∈ q then (typeWords (q.erase c)).length else 0 := by
    unfold branch
    split <;> simp
  rw [expand q h, List.length_append, List.length_append, count, count, count]

#guard typeWords [2,0,2] == [[0,2,2],[2,0,2],[2,2,0]]
#guard (typeWords [0,0,1,1,2,2]).length == 90

/-- Count recursive visits in the enumeration tree, including the root.
Each visit performs three membership tests at most. This counts nodes,
not the cost of scanning the lists or copying output words. -/
def typeVisits : Nat → List (Fin 3) → Nat
  | 0, _ => 1
  | k+1, q =>
    1 + (if 0 ∈ q then typeVisits k (q.erase 0) else 0) +
        (if 1 ∈ q then typeVisits k (q.erase 1) else 0) +
        (if 2 ∈ q then typeVisits k (q.erase 2) else 0)

theorem typeVisits_bound (q : List (Fin 3)) :
    typeVisits q.length q ≤ (q.length+1) * (typeWords q).length := by
  suffices ∀ k, ∀ l : Letters, l.length = k →
      typeVisits k l ≤ (k+1) * (typeWords l).length from this _ q rfl
  intro k
  induction k with
  | zero =>
    intro l h
    rw [List.length_eq_zero_iff.mp h]
    decide
  | succ k ih =>
    intro l h
    have ne : l ≠ [] := List.length_pos_iff.mp (by omega)
    have pos : 0 < (typeWords l).length :=
      List.length_pos_of_mem (mem_typeWords.mpr (List.Perm.refl l))
    have child (c : Fin 3) :
        (if c ∈ l then typeVisits k (l.erase c) else 0) ≤
        (k+1) * (if c ∈ l then (typeWords (l.erase c)).length else 0) := by
      split
      · rename_i hc
        exact ih _ (by rw [List.length_erase_of_mem hc,h]; omega)
      · simp
    rw [typeVisits, Nat.succ_mul (k+1)]
    conv => rhs; lhs; rhs; rw [length_typeWords l ne]
    rw [Nat.mul_add (k+1), Nat.mul_add (k+1)]
    have a := child 0
    have b := child 1
    have c := child 2
    omega

end MSSC.Covering
