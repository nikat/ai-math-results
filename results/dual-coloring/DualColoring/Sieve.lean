import DualColoring.Bridge
import DualColoring.Tags
import DualColoring.Detection
import DualColoring.Vandermonde

/-!
# One-sided detection for the explicit gain-t expansion

The summation index is exactly the one in `circuit_eq_sum`.
This module counts assignments for the explicit expansion. It makes
no assertion that listing all its terms is efficient.
-/

namespace DualColoring.Sieve
open Circuit Detection

abbrev Blocks := List (List Nat)
abbrev Edge := Nat × Nat

/-- All possible edge variables, including irrelevant pairs. -/
def names (n : Nat) : List Edge :=
  (List.range n).flatMap fun v => (List.range v).map (v, ·)

theorem mem_names {n : Nat} {e : Edge} :
    e ∈ names n ↔ e.2 < e.1 ∧ e.1 < n := by
  rcases e with ⟨v,u⟩
  simp [names]
  grind

theorem names_nodup (n : Nat) : (names n).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro v _
    exact List.Pairwise.map _ (fun a b h eq => h (Prod.mk.inj eq).2) List.nodup_range
  · apply List.Pairwise.imp _ List.nodup_range
    intro i j h x hx y hy eq
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    exact h (Prod.mk.inj eq).1

def rest (n : Nat) (w : Blocks) : List Edge :=
  (names n).filter fun e => decide (e ∉ tags w)

theorem split_names {n : Nat} {G : Graph} {w : Blocks}
    (hw : w ∈ parts G.choices n (fun _ => true)) :
    (tags w ++ rest n w).Perm (names n) := by
  apply List.perm_iff_count.mpr
  intro e
  have hr : (rest n w).Nodup := (names_nodup n).sublist List.filter_sublist
  rw [List.count_append, (tags_nodup hw).count, hr.count, (names_nodup _).count]
  by_cases h : e ∈ tags w
  · have hm := mem_names.mpr ((tags_spec hw).2 e h)
    simp [rest, hm, h]
  · simp [rest, h]

def eligible (G : Graph) (n t : Nat) : List Blocks :=
  (parts G.choices n (fun _ => true)).filter fun p => decide (Graph.gain p = t)

theorem mem_eligible {G : Graph} {n t : Nat} {p : Blocks} :
    p ∈ eligible G n t ↔ p ∈ parts G.choices n (fun _ => true) ∧ Graph.gain p = t := by
  simp [eligible]

variable {F : Type} (c : Blocks → F)

def term (p : Blocks) : Term F Edge := ⟨c p, tags p⟩

def terms (G : Graph) (n t : Nat) := (eligible G n t).map (term c)

variable [Zero F] [Mul F] [Add F] [DecidableEq F]

theorem misses {G : Graph} {n t : Nat} {w : Blocks} (hw : w ∈ eligible G n t)
    (law : Laws F) (values : List F) (distinct : values.Nodup) (nz : c w ≠ 0)
    (ht : t ≤ n) (size : 128 * (n+1) ≤ values.length) :
    128 * (values.length ^ (names n).length -
      sparseHits values (terms c G n t) (tags w) (rest n w)) <
      values.length ^ (names n).length := by
  have hu := (graph_tags_unique G n (fun _ => true)).sublist
    (show (eligible G n t).Sublist _ from List.filter_sublist)
  obtain ⟨pre, post, he⟩ := List.mem_iff_append.mp hw
  rw [he, List.pairwise_append, List.pairwise_cons] at hu
  obtain ⟨_,⟨right,_⟩,left⟩ := hu
  have len : (tags w).length = t := (tags_length w).trans (mem_eligible.mp hw).2
  have spe := (mem_eligible.mp hw).1
  have count := (split_names spe).length_eq
  rw [List.length_append, Nat.add_comm] at count
  rw [terms, he, List.map_append, List.map_cons, ← count]
  apply sparse_miss_bound law values distinct (term c w) nz (tags_nodup spe)
    _ _ _ _ _ n (by change (tags w).length ≤ n; omega) size
  · intro z hz
    rw [← List.map_append] at hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    have hmem : p ∈ eligible G n t := by
      rw [he]
      simp only [List.mem_append, List.mem_cons] at hp ⊢
      grind
    change (tags p).length ≤ (tags w).length ∧ ¬ (tags w).Perm (tags p)
    rw [len, tags_length, (mem_eligible.mp hmem).2]
    refine ⟨Nat.le_refl _, ?_⟩
    rcases List.mem_append.mp hp with hh | hh
    · exact fun h => left p hh w (by simp) h.symm
    · exact right p hh
  · exact fun e he => of_decide_eq_true (List.mem_filter.mp he).2


/-- A complete one-sided guarantee for the explicit Vandermonde expansion.
    The witness determines only the order in which assignments are counted.
    The expression being evaluated contains all the eligible partitions. -/
theorem graph_sieve [OfNat F 1] (G : Graph) {V : List Nat} {k : Nat}
    (nd : V.Nodup) (le : k ≤ V.length)
    (law : Laws F) (ct : ∀ x : F, x + x = 0) (one : (1 : F) ≠ 0)
    (mul : ∀ x y : F, x ≠ 0 → y ≠ 0 → x * y ≠ 0)
    (a : Nat → F) (inj : ∀ i, i < V.length → ∀ j, j < V.length → a i = a j → i = j)
    (values : List F) (distinct : values.Nodup) (size : 128 * (V.length+1) ≤ values.length) :
    ∃ (W : List Nat) (t : Nat), W ⊆ V ∧ W.Nodup ∧ W.length ≤ V.length ∧
      t = W.length - (V.length - k) ∧ t ≤ k ∧
      (∀ i, i < W.length → (G.relabel W).complement.degree (List.range W.length) i < t) ∧
      let T := terms (vandermonde a) (G.relabel W) W.length t
      let m := (names W.length).length
      (¬ G.Colorable V (V.length - k) → ∀ xs ys, sparseHits values T xs ys = 0) ∧
      (G.Colorable V (V.length - k) → ∃ xs ys, (xs ++ ys).Perm (names W.length) ∧
        128 * (values.length ^ m - sparseHits values T xs ys) < values.length ^ m) := by
  obtain ⟨W,t,sub,nw,order,eq,bnd,deg,dec⟩ := G.circuit_reduction nd le
  refine ⟨W,t,sub,nw,order,eq,bnd,deg,?_⟩
  dsimp only
  constructor
  · intro no xs ys
    have he : eligible (G.relabel W) W.length t = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro p hp
      exact no (dec.mpr ⟨p, mem_eligible.mp hp⟩)
    rw [terms, he, List.map_nil]
    exact sparseHits_nil _ _ _
  · intro yes
    obtain ⟨w,hw,ht⟩ := dec.mp yes
    have sep := vandermonde_separation a ct law.add_cancel
      (n := W.length) (fun i hi j hj => inj i (by omega) j (by omega))
    have nz := vandermonde_ne a one mul sep hw
    refine ⟨tags w, rest W.length w, split_names hw, ?_⟩
    exact misses (vandermonde a) (mem_eligible.mpr ⟨hw,ht⟩) law values distinct nz
      (by omega) (by omega)

end DualColoring.Sieve
