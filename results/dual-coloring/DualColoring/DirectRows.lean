import DualColoring.DirectCompile
import DualColoring.CliqueCell
import DualColoring.UniformBase

/-!
# One weighted table and one compiled substitution per root

The compiler sees only the earlier neighbors. The full weighted table
is built by independent scalar mask tests. Subfamilies are used only
in the specification of the decoder.
-/

namespace DualColoring.Direct
open Lean.Grind Lean.Grind.Semiring Lean.Grind.CommSemiring
open Square Projection Substitution Convolution Circuit Sieve

structure Kernel where
  G : Graph
  N : Nat
  t : Nat
  rank : t ≤ N
  degree : ∀ v, v < N → G.complement.degree (List.range N) v < t

variable {F : Type} [Field F] (ct : ∀ x : F, x + x = 0)
variable (K : Kernel)

abbrev Neigh (v : Nat) := K.G.earlierNeighbors v
abbrev Rows (v : Nat) := opts K.G.choices v

theorem neigh_lt {v : Nat} (hv : v < K.N) : (Neigh K v).length < K.t :=
  Nat.lt_of_le_of_lt (K.G.earlier_length_le_degree (Nat.le_of_lt hv)) (K.degree v hv)

theorem neigh_small {v u : Nat} (hu : u ∈ Neigh K v) : u < v :=
  List.mem_range.mp (List.mem_filter.mp hu).1

theorem row_neigh {v : Nat} {q : List Nat} (hq : q ∈ Rows K v) : q ⊆ Neigh K v := by
  rcases List.mem_cons.mp hq with rfl|hq
  · exact List.nil_subset _
  obtain ⟨_,_,early,blk⟩ := K.G.mem_choices.mp hq
  intro u hu
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (early u hu),
    ((K.G.block_iff _).mp blk).2 v (by simp) u (by simp [hu]) (Nat.ne_of_gt (early u hu))⟩

theorem row_unique {v : Nat} {q r : List Nat} (hq : q ∈ Rows K v) (hr : r ∈ Rows K v)
    (eq : ∀ i, i ∈ q ↔ i ∈ r) : q=r := by
  apply Graph.increasing_unique _ _ eq
  · rcases List.mem_cons.mp hq with rfl|hq
    · exact .nil
    exact (K.G.mem_choices.mp hq).2.1
  · rcases List.mem_cons.mp hr with rfl|hr
    · exact .nil
    exact (K.G.mem_choices.mp hr).2.1

theorem rows_nodup (v : Nat) : (Rows K v).Nodup :=
  List.nodup_cons.mpr ⟨fun h => K.G.choices.nonempty _ _ h rfl, K.G.choices_nodup v⟩

theorem idx_inj {α : Type} [BEq α] [LawfulBEq α] {l : List α}
    {a b : α} (ha : a ∈ l) (_hb : b ∈ l) (e : l.idxOf a = l.idxOf b) : a = b := by
  have h := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
  simp only [e, List.getElem_idxOf] at h
  exact h.symm

variable (a : Nat → F) (y : Edge → F)

abbrev roots := root K.G.choices ((model ct K.t).label a) ((model ct K.t).y y)

theorem unit_root (v : Nat) : roots ct K a y v * roots ct K a y v = 1 :=
  root_square _ _ _ (model ct K.t).ct ((model ct K.t).label_square a) v

def row (v : Nat) :=
  weight (variableAt ct K.t ∘ (Neigh K v).idxOf) ((model ct K.t).y y) v

def table (v : Nat) (hv : v < K.N) : Algebra ct K.t :=
  let J := makeSlots K.G hv K.rank (K.degree v hv)
  decode ct K.t ((masks (layout K.t)).map (cliqueCell J y))

theorem table_eq {v : Nat} (hv : v < K.N) :
    table ct K y v hv = total (Rows K v) (row ct K y v) := by
  let J := makeSlots K.G hv K.rank (K.degree v hv)
  let z := total (Rows K v) (row ct K y v)
  have h : encode ct K.t z = (masks (layout K.t)).map (cliqueCell J y) := by
    rw [encode_coeff]
    apply List.map_congr_left
    intro s hs
    exact coeff_clique_cell ct J y s hs
  change decode ct K.t _ = z
  rw [← h, decode_encode]

theorem hom_prod {R : Type} [CommSemiring R] {s : R → Prop}
    {φ : R → R} (he : IsEndo s φ) (f : Nat → R) (q : List Nat) :
    φ (prod f q) = prod (φ ∘ f) q := by
  induction q with
  | nil => exact he.one
  | cons u q ih => rw [prod, he.mul, ih, prod, Function.comp_apply]

theorem hom_sum {R : Type} [CommSemiring R] {s : R → Prop}
    {φ : R → R} (he : IsEndo s φ) {α : Type} (l : List α) (f : α → R) :
    φ (total l f) = total l (φ ∘ f) := by
  induction l with
  | nil => exact he.zero
  | cons x l ih => rw [total, he.add, ih, total, Function.comp_apply]

def prepare (v : Nat) (h : Nat → Algebra ct K.t) : Plan ct K.t :=
  compile ct K.t 0 ((Neigh K v).map (fun u => Target ct K.t (a u) (h u)))

abbrev runMap (plan : Plan ct K.t) := replay ct K.t 0 plan.saved

def effect (v : Nat) (q : List Nat) :=
  weight ((model ct K.t).label a) ((model ct K.t).y y) v q * prod (roots ct K a y) q

def Labels : Prop := ∀ i, i < K.N → ∀ j, j < K.N → a i = a j → i=j

theorem prepare_eq {v : Nat} (hv : v < K.N) (ha : Labels K a)
    {h : Nat → Algebra ct K.t} (hh : ∀ u, u<v → h u = roots ct K a y u) :
    let φ := runMap ct K (prepare ct K a v h)
    IsEndo (scalars (model ct K.t)) φ ∧
    ∀ q ∈ Rows K v, φ (row ct K y v q) = effect ct K a y v q := by
  have pref : Prefix ct K.t [] id := ⟨IsEndo.id _,fun _ _ => rfl, by simp⟩
  have nd : ((Neigh K v).map a).Nodup := by
    have nd' : (Neigh K v).Nodup := List.nodup_range.sublist List.filter_sublist
    exact List.pairwise_map.mpr (nd'.imp_of_mem fun {i j} hi hj ne eq =>
      ne (ha i (Nat.lt_trans (neigh_small K hi) hv) j (Nat.lt_trans (neigh_small K hj) hv) eq))
  have ok := plan_correct ct K.t (Neigh K v) [] a h id pref nd
    (by simpa using Nat.le_of_lt (neigh_lt K hv)) (fun u hu => by
      rw [hh _ (neigh_small K hu)]
      exact unit_root ct K a y _)
  simp only [List.length_nil, Nat.zero_add, id_eq] at ok
  obtain ⟨hom,_,image⟩ := ok
  intro φ
  change IsEndo _ φ at hom
  change ∀ u ∈ Neigh K v, φ (variableAt ct K.t ((Neigh K v).idxOf u)) = Target ct K.t (a u) (h u) at image
  refine ⟨hom,fun q hq => ?_⟩
  rw [row, weight, hom_prod hom, effect, weight, ← multiply_out]
  apply prod_congr
  intro u hu
  have ne := row_neigh K hq hu
  simp only [Function.comp_apply, hom.mul, Model.y, hom.fixed _ ⟨_,rfl⟩, image _ ne,
    Target, hh _ (neigh_small K ne), mul_assoc]
  rfl

theorem map_root {v : Nat} (hv : v < K.N) (ha : Labels K a)
    {h : Nat → Algebra ct K.t} (hh : ∀ u, u<v → h u = roots ct K a y u) :
    runMap ct K (prepare ct K a v h) (table ct K y v hv) = roots ct K a y v := by
  obtain ⟨hom, eq⟩ := prepare_eq ct K a y hv ha hh
  rw [table_eq, hom_sum hom, Function.comp_def, total_congr eq, Rows, opts, total, roots, root_eq]
  simp only [effect, weight, prod, mul_one]
  rfl

end DualColoring.Direct
