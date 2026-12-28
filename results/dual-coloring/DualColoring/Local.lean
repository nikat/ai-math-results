import DualColoring.Circuit
import DualColoring.Substitution

/-!
# A local basis step implements one free root

The basis data are supplied as a coordinate assignment and a scalar-preserving
change of variables with a left inverse. Only the active leaves are constrained.
The algorithm forms a single table containing the weighted clique choices,
uses the recorded substitutions, then returns to the original coordinates.
-/

namespace DualColoring.Local

open Lean.Grind
open Lean.Grind.Semiring Lean.Grind.CommSemiring
open DualColoring.Circuit DualColoring.Substitution

variable {ι R : Type} [CommSemiring R]
variable {P : Presentation ι R} {C : Choices} {L : Nat → R} {v : Nat}

/-- A basis at a vertex. Each active coordinate represents one earlier leaf. -/
structure Basis (P : Presentation ι R) (C : Choices) (L : Nat → R) (v : Nat) where
  active : List ι
  distinct : active.Nodup
  leaf : ι → Nat
  slot : Nat → ι
  below : ∀ j ∈ active, leaf j < v
  covers : ∀ q ∈ C.atRoot v, ∀ u ∈ q, slot u ∈ active ∧ leaf (slot u) = u
  forward : R → R
  backward : R → R
  endo : IsEndo P.scalar forward
  undo : ∀ a, backward (forward a) = a
  label : ∀ j ∈ active, forward (L (leaf j)) = P.x j

private theorem map_prod {s : R → Prop} {φ : R → R} (hφ : IsEndo s φ)
    (f : Nat → R) (q : List Nat) : φ (prod f q) = prod (φ ∘ f) q := by
  induction q with
  | nil => exact hφ.one
  | cons i q ih => rw [prod, prod, hφ.mul, ih, Function.comp_apply]

private theorem map_total {s : R → Prop} {φ : R → R} (hφ : IsEndo s φ)
    {α : Type} (xs : List α) (f : α → R) : φ (total xs f) = total xs (φ ∘ f) := by
  induction xs with
  | nil => exact hφ.zero
  | cons i q ih => rw [total, total, hφ.add, ih, Function.comp_apply]

private theorem prod_mul (f g : Nat → R) (q : List Nat) :
    prod f q * prod g q = prod (fun i => f i * g i) q := by
  induction q with
  | nil => exact mul_one _
  | cons i q ih =>
    rw [prod, prod, prod, ← ih]
    grind

namespace Basis

variable (D : Basis P C L v) (y : Nat → Nat → R)

/-- The initial table has the scalar tag product for each chosen monomial. -/
def table : R :=
  1 + total (C.atRoot v) (weight (P.x ∘ D.slot) y v)

/-- Use the already computed roots in the local basis. -/
def evaluate (previous : Nat → R) : R :=
  D.backward (P.factor D.active (D.forward ∘ previous ∘ D.leaf) (D.table y))

/-- The simultaneous substitution on a single local table computes the
original root if previous entries agree on the active coordinates. -/
theorem evaluate_eq [DecidableEq ι] (ct : ∀ a : R, a + a = 0)
    (sq : ∀ i, L i * L i = 0) (tags : ∀ v u, P.scalar (y v u))
    (previous : Nat → R) (ok : ∀ j ∈ D.active, previous (D.leaf j) = root C L y (D.leaf j)) :
    D.evaluate y previous = root C L y v := by
  let b := D.forward ∘ previous ∘ D.leaf
  have units : ∀ j ∈ D.active, b j * b j = 1 := by
    intro j hj
    simp only [b, Function.comp_apply, ok j hj]
    exact D.endo.square_one (root_square C L y ct sq (D.leaf j))
  have hf := P.factor_end D.active b
  suffices h : P.factor D.active b (D.table y) = D.forward (root C L y v) by
    exact (congrArg D.backward h).trans (D.undo _)
  rw [table, hf.add, hf.one, map_total hf, root_eq, D.endo.add, D.endo.one,
    map_total D.endo]
  congr 1
  apply total_congr
  intro q hq
  simp only [Function.comp_apply, weight, prod_mul, map_prod hf, map_prod D.endo]
  apply prod_congr
  intro u hu
  obtain ⟨active, leaf⟩ := D.covers q hq u hu
  have label := D.label _ active
  have entry := ok _ active
  rw [leaf] at label entry
  simp only [Function.comp_apply, hf.mul, hf.fixed _ (tags v u),
    P.factor_generator D.active b D.distinct units, if_pos active,
    D.endo.mul, D.endo.fixed _ (tags v u), label]
  simp only [b, Function.comp_apply, leaf, entry, mul_assoc]

end Basis

/-- The recurrence uses each vertex's local evaluator on the earlier results.
Values at indices not yet computed are immaterial by the coverage condition. -/
def localRoot (D : ∀ v, Basis P C L v) (y : Nat → Nat → R) (v : Nat) : R :=
  (D v).evaluate y (fun i => if _h : i < v then localRoot D y i else 0)
termination_by v

theorem localRoot_eq [DecidableEq ι] (D : ∀ v, Basis P C L v) (y : Nat → Nat → R)
    (ct : ∀ a : R, a + a = 0) (sq : ∀ i, L i * L i = 0)
    (tags : ∀ v u, P.scalar (y v u)) (v : Nat) :
    localRoot D y v = root C L y v := by
  rw [localRoot]
  apply (D v).evaluate_eq y ct sq tags
  intro j hj
  have h := (D v).below j hj
  rw [dif_pos h]
  exact localRoot_eq D y ct sq tags ((D v).leaf j)
termination_by v

/-- End-to-end algebraic equality with the disjoint-block recurrence.
This statement is conditional on the supplied presentation and local bases. -/
theorem local_root_identity [DecidableEq ι] (D : ∀ v, Basis P C L v) (y : Nat → Nat → R)
    (ct : ∀ a : R, a + a = 0) (sq : ∀ i, L i * L i = 0)
    (tags : ∀ v u, P.scalar (y v u)) (n : Nat) :
    activeProd (localRoot D y) (fun _ => true) n = Z C L y n (fun _ => true) := by
  rw [show localRoot D y = root C L y from funext (localRoot_eq D y ct sq tags)]
  exact free_root_identity C L y ct sq n

end DualColoring.Local
