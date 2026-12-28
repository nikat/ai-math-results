import DualColoring.Derivative
import DualColoring.Slots

/-!
# One cell of a local clique table

The clique sum has at most one term contributing at any given mask.
A cell can therefore be computed from the mask, active slots, adjacency
matrix and scalar edge tags alone.
-/

namespace DualColoring.Square
open Lean.Grind Lean.Grind.Semiring Lean.Grind.CommSemiring
open Convolution Circuit Projection

variable {F : Type} [CommSemiring F] (ct : ∀ x : F, x + x = 0)
variable {G : Graph} {v N t : Nat}

private theorem prod_perm (f : Nat → F) {p q : List Nat} (h : p.Perm q) :
    prod f p = prod f q := by
  induction h with
  | nil => rfl
  | cons a h ih => rw [prod, prod, ih]
  | swap a b q => simp only [prod]; grind
  | trans h k ih ik => exact ih.trans ik

private theorem prod_map (f : Nat → F) (g : Nat → Nat) (p : List Nat) :
    prod f (p.map g) = prod (fun i => f (g i)) p := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [List.map_cons, prod, prod, ih]

private theorem coeff_monomial (t : Nat) (slot : Nat → Nat) (q : List Nat) (c : F)
    (s : Mask) (hs : s ∈ masks (layout t)) (small : ∀ u ∈ q, slot u < t) :
    coeff ct t (prod (gen (tower ct t).model ∘ slot) q * (tower ct t).model.emb c) s =
      if s.Perm (q.map (fun u => t-1-slot u)) then c else 0 := by
  induction q generalizing s with
  | nil => simp [prod, one_mul, coeff_scalar ct t c s hs]
  | cons u q ih =>
    have ht : slot u < t := small u List.mem_cons_self
    have he : s.erase (t-1-slot u) ∈ masks (layout t) :=
      mem_masks.mpr (List.erase_sublist.trans (mem_masks.mp hs))
    rw [prod, Function.comp_apply, mul_assoc, gen_coeff_mul ct t _ _ _ ht hs,
      ih _ he (fun w hw => small w (List.mem_cons_of_mem _ hw)), List.map_cons]
    by_cases hm : t-1-slot u ∈ s
    · rw [if_pos hm]
      have eq : ∀ l, s.Perm ((t-1-slot u) :: l) ↔ (s.erase (t-1-slot u)).Perm l :=
        fun _ => ⟨fun h => ((List.perm_cons_erase hm).symm.trans h).cons_inv,
          fun h => (List.perm_cons_erase hm).trans (h.cons _)⟩
      simp only [eq]
    · rw [if_neg hm, if_neg (fun h => hm (h.symm.subset List.mem_cons_self))]

private theorem weight_coeff (t : Nat) (slot : Nat → Nat) (f : Sieve.Edge → F)
    (v : Nat) (q : List Nat) (s : Mask) (hs : s ∈ masks (layout t))
    (small : ∀ u ∈ q, slot u < t) :
    coeff ct t (weight (gen (tower ct t).model ∘ slot) ((tower ct t).model.y f) v q) s =
      if s.Perm (q.map (fun u => t-1-slot u)) then prod (fun u => f (v,u)) q else 0 := by
  let M := (tower ct t).model
  let L := gen M ∘ slot
  have e : ∀ w, weight L (M.y f) v w = prod L w * M.emb (prod (fun u => f (v,u)) w) := by
    intro w
    induction w with
    | nil => change 1 = 1 * M.emb 1; rw [M.one, one_mul]
    | cons u w ih =>
      change M.emb (f (v,u)) * L u * weight L (M.y f) v w =
        (L u * prod L w) * M.emb (f (v,u) * prod (fun i => f (v,i)) w)
      rw [ih, M.mul]
      grind
  rw [e q]
  exact coeff_monomial ct t slot q _ s hs small

/-- Index reversal converts decreasing bit numbers to generator positions. -/
def positions (t : Nat) (s : Mask) : List Nat := s.map (fun i => t-1-i)

private theorem bit_bound {s : Mask} (hs : s ∈ masks (layout t)) :
    ∀ i ∈ s, i < t := by
  intro i hi
  simpa [layout] using mask_subset hs hi

private theorem reverse_twice {q : List Nat} (small : ∀ i ∈ q, i < t) :
    positions t (positions t q) = q := by
  rw [positions, positions, List.map_map]
  exact (List.map_congr_left (l := q) (g := id) (fun i hi => by
    have := small i hi
    simp only [Function.comp_apply, id_eq]
    omega)).trans (List.map_id q)

theorem positions_nodup {s : Mask} (hs : s ∈ masks (layout t)) : (positions t s).Nodup := by
  have hd := (layout_nodup _).sublist (mem_masks.mp hs)
  rw [positions, List.nodup_iff_pairwise_ne, List.pairwise_map]
  refine hd.imp_of_mem ?_
  intro x y hx hy ne
  have := bit_bound hs x hx
  have := bit_bound hs y hy
  omega

private theorem reverse_perm (slot : Nat → Nat) (q : List Nat) (s : Mask)
    (hs : s ∈ masks (layout t)) (small : ∀ u ∈ q, slot u < t) :
    s.Perm (q.map (fun u => t-1-slot u)) ↔ (positions t s).Perm (q.map slot) := by
  have ht : ∀ i ∈ q.map slot, i < t := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
    exact small u hu
  have e : positions t (q.map slot) = q.map (fun u => t-1-slot u) := by
    rw [positions, List.map_map]; rfl
  have rev {a b} (h : List.Perm a b) : (positions t a).Perm (positions t b) := h.map _
  rw [← e]
  constructor
  · intro h
    simpa only [reverse_twice ht] using rev h
  · intro h
    simpa only [reverse_twice (bit_bound hs)] using rev h

/-- Vertex stored at an interpolation coordinate. -/
def slotLeaf (J : Slots G v N t) (i : Nat) : Nat := J.points[i]?.getD 0

private theorem nth_unique (w : List Nat) (hw : w.Nodup) (i j : Nat)
    (hi : i < w.length) (hj : j < w.length) (he : w[i]?.getD 0 = w[j]?.getD 0) :
    i = j := by
  induction w generalizing i j with
  | nil => simp at hi
  | cons a w ih =>
    obtain ⟨ha, hd⟩ := List.nodup_cons.mp hw
    cases i <;> cases j
    · rfl
    · rename_i j
      have h : j < w.length := Nat.lt_of_succ_lt_succ hj
      change a = w[j]?.getD 0 at he
      rw [List.getElem?_eq_getElem h, Option.getD_some] at he
      exact False.elim (ha (he.symm ▸ List.getElem_mem h))
    · rename_i i
      have h : i < w.length := Nat.lt_of_succ_lt_succ hi
      change w[i]?.getD 0 = a at he
      rw [List.getElem?_eq_getElem h, Option.getD_some] at he
      exact False.elim (ha (he ▸ List.getElem_mem h))
    · exact congrArg Nat.succ (ih hd _ _ (Nat.lt_of_succ_lt_succ hi)
        (Nat.lt_of_succ_lt_succ hj) he)

private theorem leaf_inj (J : Slots G v N t) {i j : Nat}
    (hi : i ∈ J.active) (hj : j ∈ J.active) (eq : slotLeaf J i = slotLeaf J j) : i = j :=
  nth_unique J.points J.nodup i j (by rw [J.length]; exact J.small i hi)
    (by rw [J.length]; exact J.small j hj) eq

/-- The empty list represents the root-only option. -/
private def rows (G : Graph) (v : Nat) : List (List Nat) := [] :: G.choices.atRoot v

private theorem rows_nodup (G : Graph) (v : Nat) : (rows G v).Nodup :=
  List.nodup_cons.mpr ⟨fun h => G.choices.nonempty v [] h rfl, G.choices_nodup _⟩

private theorem row_cover (J : Slots G v N t) {q : List Nat} (hq : q ∈ rows G v)
    {u : Nat} (hu : u ∈ q) : J.slot u ∈ J.active ∧ slotLeaf J (J.slot u) = u := by
  rcases List.mem_cons.mp hq with rfl | h
  · simp at hu
  exact J.covers q h u hu

private theorem row_block {q : List Nat} (hq : q ∈ rows G v) : G.Block (v :: q) := by
  rcases List.mem_cons.mp hq with rfl | h
  · simp [Graph.Block, G.loopless]
  exact (G.mem_choices.mp h).2.2.2

private theorem row_leaf (J : Slots G v N t) {q p : List Nat} (hq : q ∈ rows G v)
    (support : p.Perm (q.map J.slot)) : (p.map (slotLeaf J)).Perm q := by
  have h := support.map (slotLeaf J)
  rw [List.map_map, List.map_congr_left (f := slotLeaf J ∘ J.slot) (g := id)
    (fun u hu => (row_cover J hq hu).2), List.map_id] at h
  exact h

private theorem row_unique (J : Slots G v N t) {p q r : List Nat}
    (hq : q ∈ rows G v) (hr : r ∈ rows G v)
    (sq : p.Perm (q.map J.slot)) (sr : p.Perm (r.map J.slot)) : q = r := by
  have eq := (row_leaf J hq sq).symm.trans (row_leaf J hr sr)
  rcases List.mem_cons.mp hq with rfl | h
  · exact eq.symm.eq_nil.symm
  rcases List.mem_cons.mp hr with rfl | h'
  · exact eq.eq_nil
  exact G.choices_unique h h' (fun _ => eq.mem_iff)

/-- Test the active domain first, then test the root and selected leaves for
pairwise nonadjacency. Both tests use only polynomially many word operations. -/
def validCell (J : Slots G v N t) (p : List Nat) : Bool :=
  let block := v :: p.map (slotLeaf J)
  p.all (fun i => J.active.contains i) &&
    block.all (fun x => block.all (fun y => !G.adj x y))

theorem validCell_iff (J : Slots G v N t) (p : List Nat) :
    validCell J p = true ↔ (∀ i ∈ p, i ∈ J.active) ∧ G.Block (v :: p.map (slotLeaf J)) := by
  simp [validCell, List.all_eq_true, Graph.Block]

private theorem row_exists (J : Slots G v N t) {p : List Nat} (nd : p.Nodup) :
    (∃ q ∈ rows G v, p.Perm (q.map J.slot)) ↔ validCell J p = true := by
  rw [validCell_iff]
  constructor
  · rintro ⟨q,hq,hp⟩
    refine ⟨?_, by simp, ?_⟩
    · intro i hi
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (hp.subset hi)
      exact (row_cover J hq hu).1
    · have sub := ((row_leaf J hq hp).cons v).subset
      exact fun x hx y hy => (row_block hq).2 x (sub hx) y (sub hy)
  · rintro ⟨ha,blk⟩
    have hn : (p.map (slotLeaf J)).Nodup := by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact nd.imp_of_mem (fun hi hj ne eq => ne (leaf_inj J (ha _ hi) (ha _ hj) eq))
    have early : ∀ u ∈ p.map (slotLeaf J), u < v := by
      intro u hu
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
      exact J.below i (ha i hi)
    obtain ⟨q,perm,hq⟩ := G.choices_complete hn early blk
    have hq' : q ∈ rows G v := List.mem_cons.mpr hq
    refine ⟨q, hq', ?_⟩
    have inv : ∀ i ∈ p, J.slot (slotLeaf J i) = i := by
      intro i hi
      have hu := perm.symm.subset (List.mem_map.mpr ⟨i,hi,rfl⟩)
      have h := row_cover J hq' hu
      exact leaf_inj J h.1 (ha i hi) h.2
    have eq := perm.symm.map J.slot
    rw [List.map_map, List.map_congr_left (f := J.slot ∘ slotLeaf J) (g := id) (fun i hi => inv i hi), List.map_id] at eq
    exact eq

private theorem coeff_sum {α : Type} (xs : List α) (f : α → (tower ct t).carrier) (s : Mask) :
    coeff ct t (total xs f) s = total xs (fun q => coeff ct t (f q) s) := by
  induction xs with
  | nil => exact coeff_zero ct t s
  | cons a xs ih => rw [total, coeff_add, ih, total]

private theorem total_unique {α : Type} (xs : List α) (P : α → Prop) [DecidablePred P]
    (c : F) (nd : xs.Nodup)
    (only : ∀ a ∈ xs, ∀ b ∈ xs, P a → P b → a = b) :
    total xs (fun q => if P q then c else 0) = if ∃ q ∈ xs, P q then c else 0 := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    obtain ⟨ha, hd⟩ := List.nodup_cons.mp nd
    rw [total, ih hd (fun x hx y hy => only x (List.mem_cons_of_mem _ hx)
      y (List.mem_cons_of_mem _ hy))]
    by_cases h : P a
    · have no : ¬∃ q ∈ xs, P q := by
        rintro ⟨q,hq,hp⟩
        exact ha ((only a List.mem_cons_self q (List.mem_cons_of_mem _ hq) h hp).symm ▸ hq)
      rw [if_pos h, if_neg no, add_zero, if_pos ⟨a,List.mem_cons_self,h⟩]
    · simp only [if_neg h, add_comm (0 : F), add_zero]
      simp [h]

/-- Direct scalar program for an individual coefficient of a local table. -/
def cliqueCell (J : Slots G v N t) (f : Sieve.Edge → F) (s : Mask) : F :=
  let p := positions t s
  if validCell J p then prod (fun i => f (v, slotLeaf J i)) p else 0

/-- All masks, all graphs and all lawful slot assignments. In particular
the test may be used without enumerating the earlier cliques. -/
theorem coeff_clique_cell (J : Slots G v N t) (f : Sieve.Edge → F) (s : Mask)
    (hs : s ∈ masks (layout t)) :
    coeff ct t (1 + total (G.choices.atRoot v)
      (weight (gen (tower ct t).model ∘ J.slot) ((tower ct t).model.y f) v)) s =
      cliqueCell J f s := by
  let w := weight (gen (tower ct t).model ∘ J.slot) ((tower ct t).model.y f) v
  let p := positions t s
  let P := fun q : List Nat => p.Perm (q.map J.slot)
  let c := prod (fun i => f (v, slotLeaf J i)) p
  have eq (q : List Nat) (hq : q ∈ rows G v) :
      coeff ct t (w q) s = if P q then c else 0 := by
    have small := fun u (hu : u ∈ q) => J.small _ (row_cover J hq hu).1
    unfold w
    rw [weight_coeff ct t J.slot f v q s hs small]
    have iff' := reverse_perm J.slot q s hs small
    by_cases hp : P q
    · rw [if_pos (iff'.mpr hp), if_pos hp]
      exact (prod_perm (fun u => f (v,u)) (row_leaf J hq hp)).symm.trans
        (prod_map (fun u => f (v,u)) (slotLeaf J) p)
    · rw [if_neg (fun h => hp (iff'.mp h)), if_neg hp]
  change coeff ct t (total (rows G v) w) s = if validCell J p then c else 0
  rw [coeff_sum, total_congr eq,
    total_unique (rows G v) P c (rows_nodup G v) (fun _ hq _ hr => row_unique J hq hr)]
  simp only [P, p, row_exists J (positions_nodup hs)]

end DualColoring.Square
