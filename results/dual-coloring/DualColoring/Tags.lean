import DualColoring.Partitions
import DualColoring.Choices

/-!
# Distinct supports for star monomials

At each active maximum vertex the first components equal to that
vertex recover exactly the selected leaves. The remaining tags come
from the recursive partition. This also recovers singleton choices.
-/

namespace DualColoring.Circuit

/-- Each nonroot contributes the pair of its root and itself. -/
def tags : List (List Nat) → List (Nat × Nat)
  | [] => []
  | [] :: p => tags p
  | (v :: q) :: p => q.map (v, ·) ++ tags p

theorem tags_length (p : List (List Nat)) : (tags p).length = Graph.gain p := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    cases b <;> simp [tags, Graph.gain, ih]

variable {C : Choices} {n : Nat} {s : Live} {p : List (List Nat)}

theorem tags_spec (hp : p ∈ parts C n s) :
    (tags p).Nodup ∧ ∀ e ∈ tags p, e.2 < e.1 ∧ e.1 < n := by
  induction n generalizing s p with
  | zero =>
    simp [parts] at hp
    simp [hp, tags]
  | succ n ih =>
    rw [parts] at hp
    split at hp
    · obtain ⟨q, hq, h⟩ := List.mem_flatMap.mp hp
      split at h
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
        obtain ⟨d, lt⟩ := ih ha
        obtain ⟨dq, lq⟩ := opts_spec C hq
        rw [tags]
        constructor
        · apply List.nodup_append.mpr
          refine ⟨List.Pairwise.map (n, ·) (fun _ _ ne eq => ne (congrArg Prod.snd eq)) dq, d, ?_⟩
          intro x hx y hy eq
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
          subst y
          exact Nat.lt_irrefl n (lt (n, i) hy).2
        · intro e he
          rcases List.mem_append.mp he with hq' | ha'
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
            exact ⟨lq i hi, Nat.lt_succ_self n⟩
          · exact ⟨(lt e ha').1, Nat.lt_succ_of_lt (lt e ha').2⟩
      · simp at h
    · obtain ⟨d, lt⟩ := ih hp
      exact ⟨d, fun e h => ⟨(lt e h).1, Nat.lt_succ_of_lt (lt e h).2⟩⟩

theorem tags_nodup (hp : p ∈ parts C n s) : (tags p).Nodup :=
  (tags_spec hp).1

private theorem root_tags (q : List Nat) (hp : p ∈ parts C n s) :
    (((tags ((n :: q) :: p)).filter (fun e => e.1 == n)).map Prod.snd) = q := by
  have h₁ : (q.map (n, ·)).filter (fun e => e.1 == n) = q.map (n, ·) := by
    apply List.filter_eq_self.mpr
    intro e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    simp
  have h₂ : (tags p).filter (fun e => e.1 == n) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    simpa using Nat.ne_of_lt ((tags_spec hp).2 e he).2
  rw [tags, List.filter_append, h₁, h₂, List.append_nil, List.map_map]
  simp [Function.comp_def]

private theorem cancel_star {a b : List (List Nat)} {q : List Nat}
    (h : (tags ((n :: q) :: a)).Perm (tags ((n :: q) :: b))) :
    (tags a).Perm (tags b) := by
  apply List.perm_iff_count.mpr
  intro e
  have he := List.perm_iff_count.mp h e
  rw [tags, tags, List.count_append, List.count_append] at he
  exact Nat.add_left_cancel he

/-- Every pair of different occurrences in the enumerator has different
star supports, even if order is forgotten. -/
theorem tags_unique
    (distinct : ∀ v, (opts C v).Pairwise (fun q r => ¬ q.Perm r)) (n : Nat) (s : Live) :
    (parts C n s).Pairwise (fun a b => ¬ (tags a).Perm (tags b)) := by
  induction n generalizing s with
  | zero => exact List.pairwise_singleton _ _
  | succ n ih =>
    rw [parts]
    split
    · apply List.pairwise_flatMap.mpr
      constructor
      · intro q _
        split
        · apply List.pairwise_map.mpr
          exact (ih (erase s q)).imp (fun ne eq => ne (cancel_star eq))
        · exact .nil
      · apply (distinct n).imp
        intro q r ne a ha b hb eq
        split at ha
        · split at hb
          · obtain ⟨p₁, h₁, rfl⟩ := List.mem_map.mp ha
            obtain ⟨p₂, h₂, rfl⟩ := List.mem_map.mp hb
            have hh := (eq.filter (fun e => e.1 == n)).map Prod.snd
            rw [root_tags q h₁, root_tags r h₂] at hh
            exact ne hh
          · simp at hb
        · simp at ha
    · exact ih s

/-- The concrete graph enumerator satisfies the required uniqueness of
options because each nonempty leaf set appears in increasing order. -/
theorem graph_opts_unique (G : Graph) (v : Nat) :
    (opts G.choices v).Pairwise (fun q r => ¬ q.Perm r) := by
  apply List.pairwise_cons.mpr
  constructor
  · intro q hq he
    exact G.choices.nonempty v q hq he.nil_eq.symm
  · apply (G.choices_nodup v).imp_of_mem
    intro q r hq hr ne he
    exact ne (G.choices_unique hq hr (fun _ => he.mem_iff))

theorem graph_tags_unique (G : Graph) (n : Nat) (s : Live) :
    (parts G.choices n s).Pairwise (fun a b => ¬ (tags a).Perm (tags b)) :=
  tags_unique (graph_opts_unique G) n s

end DualColoring.Circuit
