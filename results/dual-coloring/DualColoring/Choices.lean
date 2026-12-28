import DualColoring.Circuit
import DualColoring.Graph

/-!
# Instantiating the free-root choices on a graph

The input is the original graph. At vertex v, enumerate all sublists of
its earlier neighbors in the complement and test the clique condition.
Every leaf set occurs in increasing order. The singleton part is already
provided by the constant term of the circuit.
-/

namespace DualColoring.Graph

private def sublists : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs =>
    let qs := sublists xs
    qs ++ qs.map (x :: ·)

private theorem sublists_length (V : List Nat) :
    (sublists V).length = 2 ^ V.length := by
  induction V with
  | nil => rfl
  | cons x xs ih =>
    simp only [sublists, List.length_append, List.length_map, ih, List.length_cons,
      Nat.pow_succ, Nat.mul_two]

private theorem mem_sublists {q V : List Nat} :
    q ∈ sublists V ↔ q.Sublist V := by
  induction V generalizing q with
  | nil => simp [sublists, List.sublist_nil]
  | cons x xs ih =>
    simp only [sublists, List.mem_append, List.mem_map, List.sublist_cons_iff, ih]
    constructor
    · rintro (a | ⟨r, h, eq⟩)
      · exact .inl a
      · exact .inr ⟨r, eq.symm, h⟩
    · rintro (a | ⟨r, eq, h⟩)
      · exact .inl a
      · exact .inr ⟨r, h, eq.symm⟩

private theorem nodup_sublists {V : List Nat} (nd : V.Nodup) :
    (sublists V).Nodup := by
  induction V with
  | nil => simp [sublists]
  | cons x xs ih =>
    obtain ⟨nm, ns⟩ := List.nodup_cons.mp nd
    have nd := ih ns
    rw [sublists]
    apply List.nodup_append.mpr
    refine ⟨nd, ?_, ?_⟩
    · exact List.Pairwise.map (x :: ·) (fun a b ne eq => ne (List.cons.inj eq).2) nd
    · intro q hq r hr eq
      obtain ⟨s, _, h⟩ := List.mem_map.mp hr
      have he := eq.trans h.symm
      exact nm ((mem_sublists.mp hq).subset (by simp [he]))

private theorem sublist_of_increasing {q V : List Nat}
    (hq : q.Pairwise (· < ·)) (hv : V.Pairwise (· < ·)) (sub : q ⊆ V) :
    q.Sublist V := by
  induction V generalizing q with
  | nil =>
    exact List.sublist_nil.mpr (List.eq_nil_iff_forall_not_mem.mpr
      (fun x hx => List.not_mem_nil (sub hx)))
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := List.pairwise_cons.mp hv
    cases q with
    | nil => exact List.nil_sublist _
    | cons y ys =>
      obtain ⟨hy, ht⟩ := List.pairwise_cons.mp hq
      have le : x ≤ y := by
        rcases List.mem_cons.mp (sub (List.mem_cons_self ..)) with eq | h
        · exact Nat.le_of_eq eq.symm
        · exact Nat.le_of_lt (hx y h)
      have tail : ys ⊆ xs := by
        intro z hz
        have := hy z hz
        exact (List.mem_cons.mp (sub (List.mem_cons.mpr (.inr hz)))).resolve_left
          (show z ≠ x by omega)
      by_cases eq : y = x
      · subst y
        exact (ih ht hs tail).cons₂ x
      · apply List.Sublist.cons x
        apply ih (List.pairwise_cons.mpr ⟨hy, ht⟩) hs
        intro z hz
        rcases List.mem_cons.mp hz with e | h
        · subst z
          exact (List.mem_cons.mp (sub (List.mem_cons_self ..))).resolve_left eq
        · exact tail h

theorem increasing_unique {q q' : List Nat} (h : q.Pairwise (· < ·))
    (h' : q'.Pairwise (· < ·)) (mem : ∀ i, i ∈ q ↔ i ∈ q') : q = q' := by
  have a := sublist_of_increasing h h' (fun i hi => (mem i).mp hi)
  have b := sublist_of_increasing h' h (fun i hi => (mem i).mpr hi)
  exact a.eq_of_length_le b.length_le

variable (G : Graph) {v n : Nat} {q : List Nat}

def earlierNeighbors (v : Nat) : List Nat :=
  (List.range v).filter (G.complement.adj v)

private def valid (v : Nat) (q : List Nat) : Bool :=
  !q.isEmpty && (v :: q).all fun x => (v :: q).all fun y => !G.adj x y

private theorem valid_iff :
    G.valid v q = true ↔ q ≠ [] ∧ G.Block (v :: q) := by
  simp [valid, Block, List.all_eq_true]

private def options (v : Nat) : List (List Nat) :=
  (sublists (G.earlierNeighbors v)).filter (G.valid v)

private theorem mem_options :
    q ∈ G.options v ↔ q ≠ [] ∧ q.Pairwise (· < ·) ∧
      (∀ i ∈ q, i < v) ∧ G.Block (v :: q) := by
  simp only [options, List.mem_filter, mem_sublists, valid_iff]
  have hs : (G.earlierNeighbors v).Pairwise (· < ·) :=
    List.Pairwise.sublist List.filter_sublist List.pairwise_lt_range
  constructor
  · rintro ⟨sub, ne, blk⟩
    refine ⟨ne, hs.sublist sub, ?_, blk⟩
    intro i hi
    exact List.mem_range.mp (List.mem_filter.mp (sub.subset hi)).1
  · rintro ⟨ne, lt, early, blk⟩
    refine ⟨sublist_of_increasing lt hs ?_, ne, blk⟩
    intro i hi
    have hv := early i hi
    have edge := ((G.block_iff _).mp blk).2 v (by simp) i (by simp [hi])
      (Nat.ne_of_gt hv)
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hv, edge⟩

/-- Nonempty leaf sets for each root, encoded in increasing order. -/
def choices : Circuit.Choices where
  atRoot := G.options
  nonempty _ _ h := (G.mem_options.mp h).1
  distinct _ _ h := List.Pairwise.imp (fun h => Nat.ne_of_lt h) (G.mem_options.mp h).2.1
  earlier _ _ h := (G.mem_options.mp h).2.2.1

theorem mem_choices :
    q ∈ G.choices.atRoot v ↔ q ≠ [] ∧ q.Pairwise (· < ·) ∧
      (∀ i ∈ q, i < v) ∧ G.Block (v :: q) :=
  G.mem_options

theorem choices_nodup (v : Nat) : (G.choices.atRoot v).Nodup := by
  have h : (G.earlierNeighbors v).Nodup :=
    List.Nodup.sublist List.filter_sublist List.nodup_range
  exact (nodup_sublists h).sublist List.filter_sublist


/-- Equality of leaf sets suffices for literal equality of choices. -/
theorem choices_unique {w : List Nat}
    (hq : q ∈ G.choices.atRoot v) (hw : w ∈ G.choices.atRoot v)
    (mem : ∀ i, i ∈ q ↔ i ∈ w) : q = w :=
  increasing_unique (G.mem_choices.mp hq).2.1 (G.mem_choices.mp hw).2.1 mem

/-- Completeness for an arbitrary ordering of the nonroot vertices.
The empty case belongs to the separate singleton option. -/
theorem choices_complete (nd : q.Nodup) (early : ∀ i ∈ q, i < v)
    (blk : G.Block (v :: q)) :
    ∃ w, w.Perm q ∧ (w = [] ∨ w ∈ G.choices.atRoot v) := by
  let le := fun a b : Nat => decide (a ≤ b)
  let w := q.mergeSort le
  have p : w.Perm q := List.mergeSort_perm q le
  refine ⟨w, p, ?_⟩
  by_cases empty : w = []
  · exact .inl empty
  right
  rw [G.mem_choices]
  have hw : w.Nodup := p.symm.nodup nd
  have ws : w.Pairwise (fun a b => le a b = true) := by
    apply List.pairwise_mergeSort
    · intro a b c
      simp only [le, decide_eq_true_eq]
      omega
    · intro a b
      simp only [le, Bool.or_eq_true, decide_eq_true_eq]
      omega
  have ordered : w.Pairwise (· < ·) := by
    apply List.Pairwise.imp _ (ws.and hw)
    intro a b h
    have hle : a ≤ b := of_decide_eq_true h.1
    exact Nat.lt_of_le_of_ne hle h.2
  refine ⟨empty, ordered, fun i hi => early i (p.subset hi), ?_⟩
  have pv := (p.cons v).subset
  exact ⟨by simp, fun x hx y hy => blk.2 x (pv hx) y (pv hy)⟩

theorem earlier_length_le_degree (hv : v ≤ n) :
    (G.earlierNeighbors v).length ≤ G.complement.degree (List.range n) v :=
  ((List.range_sublist.mpr hv).filter (G.complement.adj v)).length_le

/-- The number of nonempty options plus the singleton is bounded by
the number of masks of earlier neighbors. -/
theorem choices_length (v : Nat) :
    (G.choices.atRoot v).length + 1 ≤ 2 ^ (G.earlierNeighbors v).length := by
  let all := sublists (G.earlierNeighbors v)
  have nil : [] ∈ all := mem_sublists.mpr (List.nil_sublist _)
  have perm := List.perm_cons_erase nil
  have hp := (perm.filter (G.valid v)).length_eq
  rw [List.filter_cons_of_neg (by simp [valid])] at hp
  have len := perm.length_eq
  rw [List.length_cons] at len
  have le := List.length_filter_le (G.valid v) (all.erase [])
  rw [← sublists_length]
  change (all.filter (G.valid v)).length + 1 ≤ all.length
  omega

theorem choices_length_lt {t : Nat} (hv : v < n)
    (hd : G.complement.degree (List.range n) v < t) :
    (G.choices.atRoot v).length + 1 ≤ 2 ^ (t - 1) := by
  have le := G.earlier_length_le_degree (Nat.le_of_lt hv)
  exact Nat.le_trans (G.choices_length v) (Nat.pow_le_pow_right (by decide) (by omega))

end DualColoring.Graph

