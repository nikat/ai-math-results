import DualColoring.DirectRows

/-!
# Decoding one root by fixing a bit of the mask at a time

The algorithm stores a weighted table and the whole current product.
The candidate lists below occur only in the proof.
-/

namespace DualColoring.Direct
open Lean.Grind Lean.Grind.Semiring Lean.Grind.CommSemiring
open Square Projection Substitution Convolution Circuit Sieve

variable {F : Type} [Field F] (ct : ∀ x : F, x + x = 0)
    (K : Kernel) (y : Edge → F)

def lower (v u : Nat) : Algebra ct K.t → Algebra ct K.t :=
  change ct K.t ((Neigh K v).idxOf u) 0

theorem row_lower {v u : Nat} (hv : v < K.N) (hu : u ∈ Neigh K v)
    {q : List Nat} (hq : q ∈ Rows K v) :
    lower ct K v u (row ct K y v q) = if u ∈ q then 0 else row ct K y v q := by
  let i := (Neigh K v).idxOf u
  have hi := Nat.lt_trans (List.idxOf_lt_length_of_mem hu) (neigh_lt K hv)
  have m := move ct K.t hi (zero_mul (0 : Algebra ct K.t))
  have he : IsEndo (scalars (model ct K.t)) (lower ct K v u) := m.hom
  by_cases h : u ∈ q
  · obtain ⟨z,hz⟩ := weight_factor (variableAt ct K.t ∘ (Neigh K v).idxOf)
      ((model ct K.t).y y) h v
    change row ct K y v q = variableAt ct K.t i * z at hz
    rw [ite_eq_left h, hz, he.mul, lower, m.hit, zero_mul]
  · rw [ite_eq_right h, row, weight, hom_prod he]
    apply prod_congr
    intro j hj
    have ne : (Neigh K v).idxOf j ≠ i :=
      fun e => h ((idx_inj (row_neigh K hq hj) hu e) ▸ hj)
    simp only [Function.comp_apply, he.mul, Model.y, he.fixed _ ⟨_,rfl⟩]
    rw [lower, m.miss _ ne]

theorem split_table {v u : Nat} (hv : v < K.N) (hu : u ∈ Neigh K v)
    {cs : List (List Nat)} (sub : cs ⊆ Rows K v) :
    let f := total cs (row ct K y v)
    let lo := lower ct K v u f
    lo = total (cs.filter fun q => decide (u ∉ q)) (row ct K y v) ∧
    f + lo = total (cs.filter fun q => decide (u ∈ q)) (row ct K y v) := by
  have hi := Nat.lt_trans (List.idxOf_lt_length_of_mem hu) (neigh_lt K hv)
  have he : IsEndo (scalars (model ct K.t)) (lower ct K v u) :=
    (move ct K.t hi (zero_mul (0 : Algebra ct K.t))).hom
  induction cs with
  | nil =>
    simp only [total, he.zero, List.filter_nil, add_zero, and_self]
  | cons q cs ih =>
    obtain ⟨h1,h2⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    have hq := row_lower ct K y hv hu (sub (List.mem_cons_self ..))
    simp only [total, he.add, List.filter_cons, decide_eq_true_eq, hq]
    by_cases h : u ∈ q
    · simp only [h, _root_.not_true, ↓reduceIte, total, add_comm (0 : Algebra ct K.t),
        add_zero, add_assoc, h1]
      rw [← h1, h2]
      exact ⟨True.intro,rfl⟩
    · simp only [h, not_false_eq_true, ↓reduceIte, total]
      refine ⟨by rw [h1], ?_⟩
      generalize row ct K y v q = x
      generalize total cs (row ct K y v) = z at *
      calc
        _ = (x+x) + (z + lower ct K v u z) := by grind
        _ = _ := by rw [(model ct K.t).ct, add_comm, add_zero, h2]

structure Selection where
  picked : List Nat
  product : Algebra ct K.t
  tests : Nat

variable [DecidableEq F]

def select (v : Nat) (φ : Algebra ct K.t → Algebra ct K.t) (b : Algebra ct K.t) :
    List Nat → Algebra ct K.t → Algebra ct K.t → Selection ct K
  | [], _, z => ⟨[],z,0⟩
  | u :: us, f, z =>
    let lo := lower ct K v u f
    let first := b * φ lo
    if (model ct K.t).top first = 0 then
      let r := select v φ b us (f + lo) (z + first)
      ⟨u :: r.picked,r.product,r.tests+1⟩
    else
      let r := select v φ b us lo first
      ⟨r.picked,r.product,r.tests+1⟩

theorem select_count (v : Nat) (φ : Algebra ct K.t → Algebra ct K.t) (b : Algebra ct K.t)
    (us : List Nat) (f z : Algebra ct K.t) :
    (select ct K v φ b us f z).tests = us.length := by
  induction us generalizing f z with
  | nil => rfl
  | cons u us ih =>
    rw [select]
    dsimp only
    split <;> simp only [ih, List.length_cons]


theorem select_correct {v : Nat} (hv : v < K.N)
    {φ : Algebra ct K.t → Algebra ct K.t} (he : IsEndo (scalars (model ct K.t)) φ)
    (b : Algebra ct K.t) (us : List Nat) (rest : us ⊆ Neigh K v)
    (cs : List (List Nat)) (sub : cs ⊆ Rows K v) (nd : cs.Nodup)
    (sep : ∀ q ∈ cs, ∀ r ∈ cs, (∀ u ∈ us, u ∈ q ↔ u ∈ r) → q=r)
    (f z : Algebra ct K.t) (hf : f = total cs (row ct K y v))
    (hz : z = b * φ f) (nz : (model ct K.t).top z ≠ 0) :
    let r := select ct K v φ b us f z
    ∃ q ∈ cs, r.picked = us.filter (fun u => decide (u ∈ q)) ∧
      r.product = b * φ (row ct K y v q) ∧ (model ct K.t).top r.product ≠ 0 := by
  induction us generalizing cs f z with
  | nil =>
    cases cs with
    | nil =>
      rw [hz, hf, total, he.zero, mul_zero, (model ct K.t).top_zero] at nz
      contradiction
    | cons q cs =>
      have tail : cs = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro r hr
        have eq := sep q (List.mem_cons_self ..) r (List.mem_cons_of_mem _ hr) (by simp)
        exact (List.nodup_cons.mp nd).1 (eq ▸ hr)
      subst cs
      rw [total, total, add_zero] at hf
      exact ⟨q,List.mem_cons_self,rfl,by simpa [select,hf] using hz,nz⟩
  | cons u us ih =>
    have hu := rest (List.mem_cons_self ..)
    have hs : us ⊆ Neigh K v := fun _ h => rest (List.mem_cons_of_mem _ h)
    have s := split_table ct K y hv hu sub
    rw [← hf] at s
    obtain ⟨low,high⟩ := s
    rw [select]
    dsimp only
    split
    next miss =>
      have e : z + b * φ (lower ct K v u f) = b * φ (f + lower ct K v u f) := by
        rw [hz, he.add, left_distrib]
      have ok : (model ct K.t).top (z + b * φ (lower ct K v u f)) ≠ 0 := by
        rw [(model ct K.t).top_add, miss, add_zero]
        exact nz
      have sep' : ∀ q ∈ cs.filter (fun q => decide (u ∈ q)),
          ∀ r ∈ cs.filter (fun q => decide (u ∈ q)),
          (∀ j ∈ us, j ∈ q ↔ j ∈ r) → q = r := by
        intro q hq r hr eq
        obtain ⟨hq,yes⟩ := List.mem_filter.mp hq
        obtain ⟨hr,yes'⟩ := List.mem_filter.mp hr
        apply sep q hq r hr
        intro j hj
        rcases List.mem_cons.mp hj with e|h
        · subst j
          exact iff_of_true (_root_.of_decide_eq_true yes) (_root_.of_decide_eq_true yes')
        · exact eq j h
      obtain ⟨q,hq,eq,pr,nq⟩ := ih hs _ (fun _ h => sub (List.mem_filter.mp h).1)
        (nd.sublist List.filter_sublist) sep' _ _ high e ok
      · obtain ⟨hq,yes⟩ := List.mem_filter.mp hq
        exact ⟨q,hq,by rw [List.filter_cons,ite_eq_left yes,eq],pr,nq⟩
    next hit =>
      have sep' : ∀ q ∈ cs.filter (fun q => decide (u ∉ q)),
          ∀ r ∈ cs.filter (fun q => decide (u ∉ q)),
          (∀ j ∈ us, j ∈ q ↔ j ∈ r) → q = r := by
        intro q hq r hr eq
        obtain ⟨hq,no⟩ := List.mem_filter.mp hq
        obtain ⟨hr,no'⟩ := List.mem_filter.mp hr
        apply sep q hq r hr
        intro j hj
        rcases List.mem_cons.mp hj with e|h
        · subst j
          exact iff_of_false (_root_.of_decide_eq_true no) (_root_.of_decide_eq_true no')
        · exact eq j h
      obtain ⟨q,hq,eq,pr,nq⟩ := ih hs _ (fun _ h => sub (List.mem_filter.mp h).1)
        (nd.sublist List.filter_sublist) sep' _ _ low rfl hit
      · obtain ⟨hq,no⟩ := List.mem_filter.mp hq
        exact ⟨q,hq,by simp only [List.filter_cons, decide_eq_true_eq, _root_.of_decide_eq_true no,
          ↓reduceIte,eq],pr,nq⟩

theorem select_root {v : Nat} (hv : v < K.N)
    {φ : Algebra ct K.t → Algebra ct K.t} (he : IsEndo (scalars (model ct K.t)) φ)
    (b f z : Algebra ct K.t) (hf : f = table ct K y v hv)
    (hz : z = b * φ f) (nz : (model ct K.t).top z ≠ 0) :
    let r := select ct K v φ b (Neigh K v) f z
    r.picked ∈ Rows K v ∧ r.product = b * φ (row ct K y v r.picked) ∧
      (model ct K.t).top r.product ≠ 0 := by
  have sep : ∀ q ∈ Rows K v, ∀ r ∈ Rows K v,
      (∀ u ∈ Neigh K v, u ∈ q ↔ u ∈ r) → q = r := by
    intro q hq r hr eq
    apply row_unique K hq hr
    intro i
    exact ⟨fun h => (eq i (row_neigh K hq h)).mp h,fun h => (eq i (row_neigh K hr h)).mpr h⟩
  obtain ⟨q,hq,eq,pr,nq⟩ := select_correct ct K y hv he b _ (List.Subset.refl _)
    _ (List.Subset.refl _) (rows_nodup K v) sep f z (hf.trans (table_eq ct K y hv)) hz nz
  have e : (Neigh K v).filter (fun u => decide (u ∈ q)) = q := by
    apply Graph.increasing_unique
    · exact List.pairwise_lt_range.sublist (List.filter_sublist.trans List.filter_sublist)
    · rcases List.mem_cons.mp hq with rfl|h
      · exact .nil
      exact (K.G.mem_choices.mp h).2.1
    · intro i
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right,fun h => ⟨row_neigh K hq h,h⟩⟩
  dsimp only
  rw [eq, e]
  exact ⟨hq,pr,nq⟩

end DualColoring.Direct
