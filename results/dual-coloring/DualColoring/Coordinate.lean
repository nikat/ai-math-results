import DualColoring.Projection
import DualColoring.Scale
import DualColoring.Local

/-!
# What the top coordinate of the circuit computes

The interface states how the top coordinate acts on scalar multiples of
basis monomials. The Vandermonde action on products of labels is derived.
-/
namespace DualColoring.Projection

open Lean.Grind Lean.Grind.Semiring Lean.Grind.CommSemiring
open Circuit Sieve

variable {F R : Type} [CommSemiring F] [CommSemiring R]

structure Model (F R : Type) [CommSemiring F] [CommSemiring R] where
  emb : F → R
  zero : emb 0 = 0
  one : emb 1 = 1
  add : ∀ x y, emb (x + y) = emb x + emb y
  mul : ∀ x y, emb (x * y) = emb x * emb y
  ct : ∀ x : R, x + x = 0
  e : List R
  sq : Sq e
  top : R → F
  top_zero : top 0 = 0
  top_add : ∀ x y, top (x+y) = top x + top y
  full : ∀ c, top (emb c * vol e) = c
  short : ∀ c xs, (∀ x ∈ xs, x ∈ e) → xs.length < e.length → top (emb c * vol xs) = 0

namespace Model

variable (M : Model F R) (a : Nat → F)

def label (i : Nat) : R := form M.e (M.emb (a i))

theorem label_square (i : Nat) : M.label a i * M.label a i = 0 :=
  form_square M.ct M.sq _

theorem prod_append (f : Nat → R) (p q : List Nat) :
    prod f (p ++ q) = prod f p * prod f q := by
  induction p with
  | nil => exact (one_mul _).symm
  | cons i p ih => rw [List.cons_append, prod, prod, ih, mul_assoc]

theorem emb_vand (q : List Nat) :
    M.emb (vandermondeProduct a q) = vandermondeProduct (M.emb ∘ a) q := by
  have push (f : Nat → F) (p : List Nat) :
      M.emb (prod f p) = prod (M.emb ∘ f) p := by
    induction p with
    | nil => exact M.one
    | cons i p ih => rw [prod, prod, M.mul, ih, Function.comp_apply]
  induction q with
  | nil => exact M.one
  | cons i q ih =>
    rw [vandermondeProduct, vandermondeProduct, product_fold (fun j => a i + a j),
      product_fold (fun j => (M.emb ∘ a) i + (M.emb ∘ a) j), M.mul, ih, push]
    simp only [Function.comp_def, M.add]

theorem long_zero (q : List Nat) (h : M.e.length < q.length) :
    prod (M.label a) q = 0 := by
  have len : (q.take M.e.length).length = M.e.length := by simp [Nat.le_of_lt h]
  have ne : q.drop M.e.length ≠ [] := by
    intro hd
    have hh := List.length_drop (i := M.e.length) (l := q)
    rw [hd, List.length_nil] at hh
    omega
  have step := full_product M.ct (M.emb ∘ a) M.sq (q.take M.e.length) len
  change prod (M.label a) _ = _ at step
  rw [← List.take_append_drop M.e.length q, prod_append, step]
  cases hh : q.drop M.e.length with
  | nil => contradiction
  | cons i p =>
    rw [prod]
    have hz : M.label a i * vol M.e = 0 := annihilate M.sq _
    generalize vandermondeProduct (M.emb ∘ a) (q.take M.e.length) = z
    calc
      _ = z * (M.label a i * vol M.e) * prod (M.label a) p := by grind
      _ = 0 := by rw [hz, mul_zero, zero_mul]

theorem short_zero (q : List Nat) (c : F) (xs : List R)
    (sub : ∀ x ∈ xs, x ∈ M.e) (h : xs.length + q.length < M.e.length) :
    M.top (M.emb c * vol xs * prod (M.label a) q) = 0 := by
  induction q generalizing xs c with
  | nil =>
    rw [prod, mul_one]
    exact M.short c xs sub h
  | cons i q ih =>
    rw [prod]
    suffices ∀ es : List R, (∀ x ∈ es, x ∈ M.e) →
        M.top (M.emb c * vol xs * (form es (M.emb (a i)) * prod (M.label a) q)) = 0 from
      this M.e (fun _ hx => hx)
    rw [List.length_cons] at h
    intro es
    induction es generalizing c with
    | nil => simp [form, zero_mul, mul_zero, M.top_zero]
    | cons x es he =>
      intro he'
      have h1 := ih c (x :: xs) (by simpa using And.intro (he' x (by simp)) sub)
        (by simp only [List.length_cons]; omega)
      have h2 := he (c * a i) (fun z hz => he' z (by simp [hz]))
      rw [M.mul] at h2
      change M.top (M.emb c * (x * vol xs) * prod (M.label a) q) = 0 at h1
      rw [form, right_distrib, left_distrib, M.top_add]
      generalize prod (M.label a) q = p at *
      generalize form es (M.emb (a i)) = u at *
      rw [show M.emb c * vol xs * (x * p) = M.emb c * (x * vol xs) * p by grind, h1,
        show M.emb c * vol xs * (M.emb (a i) * u * p) =
          M.emb c * M.emb (a i) * vol xs * (u * p) by grind, h2, add_zero]

theorem projected (q : List Nat) (c : F) :
    M.top (M.emb c * prod (M.label a) q) =
      if q.length = M.e.length then vandermondeProduct a q * c else 0 := by
  split
  next eq =>
    have full_eq := full_product M.ct (M.emb ∘ a) M.sq q eq
    change prod (M.label a) _ = _ at full_eq
    rw [full_eq, ← M.emb_vand, ← mul_assoc, ← M.mul, M.full, mul_comm]
  next ne =>
    by_cases h : q.length < M.e.length
    · simpa [vol, mul_one] using M.short_zero a q c [] (by simp) (by simp [h])
    · rw [M.long_zero a q (by omega), mul_zero, M.top_zero]

def y (f : Edge → F) (v u : Nat) : R := M.emb (f (v,u))

def scalar (f : Edge → F) (es : List Edge) : F := (es.map f).foldr (· * ·) 1

theorem scalar_append (f : Edge → F) (es ds : List Edge) :
    scalar f (es ++ ds) = scalar f es * scalar f ds := by
  induction es with
  | nil => exact (one_mul _).symm
  | cons e es ih =>
    change f e * scalar f (es ++ ds) = f e * scalar f es * scalar f ds
    rw [ih, mul_assoc]

theorem star (f : Edge → F) (v : Nat) (q : List Nat) :
    weight (M.label a) (M.y f) v q =
      M.emb (scalar f (q.map (v, ·))) * prod (M.label a) q := by
  induction q with
  | nil => change 1 = M.emb 1 * 1; rw [M.one, mul_one]
  | cons i q ih =>
    change M.emb (f (v,i)) * M.label a i * weight (M.label a) (M.y f) v q =
      M.emb (f (v,i) * scalar f (q.map (v, ·))) * (M.label a i * prod (M.label a) q)
    rw [M.mul, ih]
    grind

theorem split_value (f : Edge → F) (p : Blocks) (ne : ∀ b ∈ p, b ≠ []) :
    value (M.label a) (M.y f) p =
      M.emb (scalar f (tags p)) * prod (M.label a) ((tags p).map Prod.snd) := by
  induction p with
  | nil => change 1 = M.emb 1 * 1; rw [M.one, mul_one]
  | cons b p ih =>
    cases b with
    | nil => exact False.elim (ne [] (by simp) rfl)
    | cons v q =>
      have he : (q.map (v, ·)).map Prod.snd = q := by
        rw [List.map_map]; exact List.map_id q
      rw [value, M.star, ih (fun b hb => ne b (by simp [hb])), tags, scalar_append,
        M.mul, List.map_append, he, prod_append]
      grind

theorem value_top (f : Edge → F) (p : Blocks) (ne : ∀ b ∈ p, b ≠ []) :
    M.top (value (M.label a) (M.y f) p) =
      if Graph.gain p = M.e.length then vandermonde a p * scalar f (tags p) else 0 := by
  rw [M.split_value a f p ne, M.projected, List.length_map, tags_length]
  rfl

theorem sum_top {G : Graph} {n : Nat} (ps : List Blocks)
    (sub : ps ⊆ parts G.choices n (fun _ => true)) (chosen outside : List Edge)
    (hd : (chosen ++ outside).Perm (names n)) (xs ys : List F) :
    M.top (Circuit.total ps (value (M.label a) (M.y (tagValue chosen outside xs ys)))) =
      Detection.sparseEval
        ((ps.filter (fun p => decide (Graph.gain p = M.e.length))).map (term (vandermonde a)))
        chosen outside xs ys := by
  unfold Detection.sparseEval
  induction ps with
  | nil => exact M.top_zero
  | cons p ps ih =>
    have hp := sub (List.mem_cons_self ..)
    have ne : ∀ b ∈ p, b ≠ [] := fun b hb => ((G.parts_sound hp).2 b hb).1
    have cov : tags p ⊆ chosen ++ outside :=
      fun _ he => hd.symm.subset (mem_names.mpr ((tags_spec hp).2 _ he))
    rw [Circuit.total, M.top_add, ih (fun _ h => sub (List.mem_cons_of_mem _ h)),
      M.value_top a _ p ne, List.filter_cons]
    by_cases he : Graph.gain p = M.e.length
    · simp only [he, decide_true, ↓reduceIte, List.map_cons, Detection.total, term]
      rw [scale_eq_product _ _ _ (tags_nodup hp) (hd.symm.nodup (names_nodup n)) cov]
      rfl
    · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [add_comm, add_zero]

/-- The global product's top coordinate agrees for each assignment, not
    just in distribution, with the explicit sparse polynomial. -/
theorem circuit_top (G : Graph) (n : Nat) (chosen outside : List Edge)
    (hd : (chosen ++ outside).Perm (names n)) (xs ys : List F) :
    M.top (activeProd (root G.choices (M.label a) (M.y (tagValue chosen outside xs ys)))
      (fun _ => true) n) =
      Detection.sparseEval (terms (vandermonde a) G n M.e.length) chosen outside xs ys := by
  rw [circuit_eq_sum _ _ _ M.ct (M.label_square a)]
  exact M.sum_top a _ (List.Subset.refl _) chosen outside hd xs ys

/-- The same equality with the recorded local substitution plans. -/
theorem local_top {ι : Type} [DecidableEq ι] (G : Graph) (n : Nat)
    (P : Substitution.Presentation ι R)
    (D : ∀ v, Local.Basis P G.choices (M.label a) v) (hs : ∀ b, P.scalar (M.emb b))
    (chosen outside : List Edge) (hd : (chosen ++ outside).Perm (names n)) (xs ys : List F) :
    M.top (activeProd (Local.localRoot D (M.y (tagValue chosen outside xs ys)))
      (fun _ => true) n) =
      Detection.sparseEval (terms (vandermonde a) G n M.e.length) chosen outside xs ys := by
  rw [Local.local_root_identity D (M.y (tagValue chosen outside xs ys))
    M.ct (M.label_square a) (fun _ _ => hs _) n, Z_eq_sum]
  exact M.sum_top a _ (List.Subset.refl _) chosen outside hd xs ys

end Model
end DualColoring.Projection
