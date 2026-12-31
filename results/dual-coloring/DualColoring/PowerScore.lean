import DualColoring.DirectRecover
import DualColoring.PowerSplit

/-!
# Power-sum tags on actual edges

Each ordered edge receives its positive index in the complement edge list.
The formal expansion and its witness are used only in the counting proof.
The trial computes each scalar by a power sum on the received samples.
-/

namespace DualColoring.Direct
open Lean.Grind Lean.Grind.Semiring Lean.Grind.CommSemiring
open Square Projection Substitution Convolution Circuit Sieve

def edges (G : Graph) (n : Nat) : List Edge :=
  (names n).filter fun e => G.complement.adj e.1 e.2

theorem mem_edges {G : Graph} {n : Nat} {e : Edge} :
    e ∈ edges G n ↔ e.2 < e.1 ∧ e.1 < n ∧ G.complement.adj e.1 e.2 = true := by
  rw [edges,List.mem_filter,mem_names,and_assoc]

theorem edges_nd (G : Graph) (n : Nat) : (edges G n).Nodup :=
  (names_nodup n).sublist List.filter_sublist

theorem tags_subset {G : Graph} {n : Nat} {p : Blocks}
    (hp : p ∈ parts G.choices n (fun _ => true)) : tags p ⊆ edges G n := by
  have good : ∀ e ∈ tags p, G.adj e.1 e.2 = false := by
    have h : ∀ b ∈ p, G.Block b := (G.parts_sound hp).2
    clear hp
    induction p with
    | nil => simp [tags]
    | cons b p ih =>
      cases b with
      | nil => exact False.elim ((h [] (by simp)).1 rfl)
      | cons v q =>
        intro e he
        rcases List.mem_append.mp he with he|he
        · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
          exact (h _ (List.mem_cons_self ..)).2 v (by simp) u (by simp [hu])
        · exact ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm)) _ he
  intro e he
  obtain ⟨h,l⟩ := (tags_spec hp).2 _ he
  exact mem_edges.mpr ⟨h,l,by simp [Graph.complement, Nat.ne_of_gt h, good e he]⟩

variable (K : Kernel)

abbrev M := (edges K.G K.N).length
def number (e : Edge) := (edges K.G K.N).idxOf e + 1
def code (p : Blocks) := (tags p).map (number K)
abbrev valid := eligible K.G K.N K.t

theorem code_len {p : Blocks} (hp : p ∈ valid K) :
    (code K p).length = K.t := by
  rw [code,List.length_map,tags_length,(mem_eligible.mp hp).2]

theorem code_pos (p : Blocks) (i : Nat) (hi : i ∈ code K p) : 0 < i := by
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hi
  exact Nat.succ_pos _

theorem code_nd {p : Blocks} (hp : p ∈ valid K) : (code K p).Nodup := by
  have h := (mem_eligible.mp hp).1
  apply List.pairwise_map.mpr
  apply (tags_nodup h).imp_of_mem
  intro i j hi hj ne eq
  exact ne (idx_inj (tags_subset h hi) (tags_subset h hj) (Nat.succ.inj eq))

theorem sum_limit {l : List Nat} {m : Nat} (h : ∀ i ∈ l, i ≤ m) :
    l.sum ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have a := h i (List.mem_cons_self ..)
    have b := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    rw [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem code_degree {p : Blocks} (hp : p ∈ valid K) : (code K p).sum ≤ K.t * M K := by
  rw [← code_len K hp]
  apply sum_limit
  intro i hi
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
  exact List.idxOf_lt_length_of_mem (tags_subset (mem_eligible.mp hp).1 he)

def edgeAt (i : Nat) := (edges K.G K.N)[i-1]?.getD (0,0)

theorem decode_code {p : Blocks} (hp : p ∈ valid K) :
    (code K p).map (edgeAt K) = tags p := by
  rw [code,List.map_map]
  refine Eq.trans ?_ (List.map_id (tags p))
  apply List.map_congr_left
  intro e he
  have hi := List.idxOf_lt_length_of_mem (tags_subset (mem_eligible.mp hp).1 he)
  simp only [Function.comp_apply,edgeAt,number,Nat.add_sub_cancel,
    List.getElem?_eq_getElem hi,List.getElem_idxOf,Option.getD_some,id_eq]

theorem distinct_codes : (valid K).Pairwise (fun p q => ¬(code K p).Perm (code K q)) := by
  have h := (graph_tags_unique K.G K.N (fun _ => true)).sublist
    (show (valid K).Sublist _ from List.filter_sublist)
  apply h.imp_of_mem
  intro p q hp hq ne e
  have he := e.map (edgeAt K)
  rw [decode_code K hp,decode_code K hq] at he
  exact ne he

variable {F : Type} [Field F] (ct : ∀ x : F, x + x = 0)
    (a : Nat → F)

def powers (xs : List F) (e : Edge) := Grid.powerSum xs (number K e)

def series (ps : List Blocks) : Grid.Sparse F :=
  ps.flatMap fun p => Grid.expand K.t (code K p) (vandermonde a p)

theorem power_bound : Grid.Bounded (series K a (valid K)) K.t (K.t * M K) := by
  intro z hz
  obtain ⟨p,hp,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨len,le⟩ := Grid.expand_bound K.t (code K p) (vandermonde a p) z hz
  exact ⟨len,Nat.le_trans le (code_degree K hp)⟩

theorem prod_power (xs : List F) (es : List Edge) :
    prod (Grid.powerSum xs) (es.map (number K)) = Model.scalar (powers K xs) es := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [List.map_cons,prod,ih]; rfl

theorem power_eval (ha : Labels K a) (xs : List F) (len : xs.length = K.t) :
    Grid.evaluate (series K a (valid K)) xs = score ct K a (powers K xs) := by
  rw [score_sum ct K a _ ha,series,Grid.evaluate,total_flatMap]
  apply total_congr
  intro p _
  change Grid.evaluate (Grid.expand K.t (code K p) (vandermonde a p)) xs = _
  rw [← len,Grid.eval_expand,code,prod_power,mul_comm]
  rfl


theorem power_coefficient {p : Blocks} (hp : p ∈ valid K) :
    Grid.coeff (series K a (valid K)) (code K p) = vandermonde a p := by
  let f := fun q => Grid.coeff (Grid.expand K.t (code K q) (vandermonde a q)) (code K p)
  have entry (q : Blocks) (hq : q ∈ valid K) :
      f q = if (code K q).Perm (code K p) then vandermonde a q else 0 := by
    have h := Grid.coeff_expand (code K p) (code_pos K p) (code K q) (code_nd K hq)
      (by rw [code_len K hp,code_len K hq]; exact Nat.le_refl _) (vandermonde a q)
    rw [code_len K hp] at h
    exact h
  have discard (l : List Blocks) (sub : l ⊆ valid K)
      (ne : ∀ q ∈ l, ¬(code K q).Perm (code K p)) : total l f = 0 := by
    induction l with
    | nil => rfl
    | cons q l ih =>
      rw [total, entry q (sub (List.mem_cons_self ..)), ite_eq_right (ne q (List.mem_cons_self ..)),
        ih (fun _ h => sub (List.mem_cons_of_mem _ h)) (fun _ h => ne _ (List.mem_cons_of_mem _ h)),
        add_zero]
  have nd := distinct_codes K
  obtain ⟨l,r,e⟩ := List.mem_iff_append.mp hp
  rw [e,List.pairwise_append,List.pairwise_cons] at nd
  obtain ⟨_,⟨right,_⟩,left⟩ := nd
  have h1 : total l f = 0 := discard l (by rw [e]; exact List.subset_append_left _ _)
    (fun q hq => left q hq p (List.mem_cons_self ..))
  have h2 : total r f = 0 := discard r
    (by rw [e]; exact fun _ h => List.mem_append_right _ (List.mem_cons_of_mem _ h))
    (fun q hq h => right q hq h.symm)
  rw [series,Grid.coeff,total_flatMap]
  change total (valid K) f = _
  rw [e,total_append,total,h1,h2,add_zero,add_comm,add_zero,entry p hp,
    ite_eq_left (List.Perm.refl _)]

include ct in
theorem power_nonzero (ha : Labels K a) {p : Blocks} (hp : p ∈ valid K) :
    Grid.Nonzero (series K a (valid K)) := by
  refine ⟨code K p,?_⟩
  rw [power_coefficient K a hp]
  exact vandermonde_ne a (Ne.symm Field.zero_ne_one)
    (fun _ _ x y h => (Field.of_mul_eq_zero h).elim x y)
    (vandermonde_separation a ct (field_laws ct).add_cancel ha) (mem_eligible.mp hp).1

variable [DecidableEq F]

def trial (xs : List F) := solve ct K a (powers K xs)

theorem trial_sound (ha : Labels K a) (xs : List F) {p : Blocks}
    (ok : trial K ct a xs = some p) : p ∈ valid K :=
  solve_sound ct K a (powers K xs) ha ok

theorem trial_bound (ha : Labels K a) {p : Blocks} (hp : p ∈ valid K)
    (values : List F) (nd : values.Nodup) (wide : 128 * (K.t * M K) < values.length) :
    128 * ((Detection.assignments values K.t).countP fun xs =>
      (trial K ct a xs).isNone) < values.length ^ K.t := by
  have eq : ((Detection.assignments values K.t).countP fun xs =>
      (trial K ct a xs).isNone) = Grid.misses values K.t (series K a (valid K)) := by
    apply List.countP_congr
    intro xs hx
    rw [decide_eq_true_eq,power_eval K ct a ha xs (Grid.assignment_length hx)]
    simp only [trial, Option.isNone_iff_eq_none,fail_iff]
  rw [eq]
  exact Grid.strict ct values nd (power_bound K a) (power_nonzero K ct a ha hp) wide

end DualColoring.Direct
