import DualColoring.Vandermonde

/-!
# Vandermonde identity inside a characteristic-two algebra

Horner evaluation describes the label with coefficients 1, a, ..., a^(t-1).
Triangular elimination on a list of generators proves the full product
identity directly, without assuming a determinant formula.
-/
namespace DualColoring.Projection
open Lean.Grind Lean.Grind.Semiring Lean.Grind.CommSemiring
open Circuit

variable {R : Type} [CommSemiring R]

def form : List R → R → R
  | [], _ => 0
  | x :: e, a => x + a * form e a

def vol (e : List R) : R := e.foldr (· * ·) 1

def Sq (e : List R) : Prop := ∀ x ∈ e, x * x = 0

def tri (a : R) : List R → List R
  | [] => []
  | x :: e => form (x :: e) a :: tri a e

theorem tri_length (a : R) (e : List R) : (tri a e).length = e.length := by
  induction e <;> simp [tri, *]

theorem form_square (ct : ∀ x : R, x + x = 0) {e : List R} (sq : Sq e) (a : R) :
    form e a * form e a = 0 := by
  induction e with
  | nil => exact zero_mul _
  | cons x e ih =>
    have h := ih (fun u hu => sq u (by simp [hu]))
    rw [form, sq_add ct, sq x (by simp)]
    calc
      _ = 0 + a * a * (form e a * form e a) := by grind
      _ = 0 := by rw [h, mul_zero, add_zero]

theorem tri_sq (ct : ∀ x : R, x + x = 0) {e : List R} (sq : Sq e) (a : R) :
    Sq (tri a e) := by
  induction e with
  | nil => simp [tri, Sq]
  | cons x e ih =>
    rw [tri]
    intro u hu
    rcases List.mem_cons.mp hu with rfl | h
    · exact form_square ct sq a
    · exact ih (fun z hz => sq z (by simp [hz])) u h

theorem annihilate {e : List R} (sq : Sq e) (a : R) : form e a * vol e = 0 := by
  induction e with
  | nil => exact zero_mul _
  | cons x e ih =>
    have h := ih (fun u hu => sq u (by simp [hu]))
    change (x + a * form e a) * (x * vol e) = 0
    calc
      _ = x * x * vol e + a * x * (form e a * vol e) := by grind
      _ = 0 := by rw [h, sq x (by simp), zero_mul, mul_zero, add_zero]

theorem tri_vol {e : List R} (sq : Sq e) (a : R) : vol (tri a e) = vol e := by
  induction e with
  | nil => rfl
  | cons x e ih =>
    have hs : Sq e := fun u hu => sq u (by simp [hu])
    change (x + a * form e a) * vol (tri a e) = x * vol e
    rw [ih hs, right_distrib, mul_assoc a, annihilate hs, mul_zero, add_zero]

theorem eliminate (ct : ∀ x : R, x + x = 0) (x a b : R) (e : List R) :
    form (x :: e) b = form (x :: e) a + (a + b) * form (tri a e) b := by
  induction e generalizing x with
  | nil => simp [form, tri, mul_zero, add_zero]
  | cons u e ih =>
    rw [tri]
    change x + b * form (u :: e) b =
      x + a * form (u :: e) a + (a + b) * (form (u :: e) a + b * form (tri a e) b)
    rw [ih u]
    generalize form (u :: e) a = z
    generalize form (tri a e) b = w
    calc
      _ = (x + b * (z + (a + b) * w)) + (a * z + a * z) := by rw [ct, add_zero]
      _ = _ := by grind

theorem prod_under (a : R) (f g : Nat → R) (q : List Nat)
    (h : ∀ i, a * f i = a * g i) :
    a * prod f q = a * prod g q := by
  induction q with
  | nil => rfl
  | cons i q ih =>
    rw [prod, prod, ← mul_assoc, h, mul_assoc, mul_comm (g i), ← mul_assoc, ih]
    grind

theorem multiply_out (f g : Nat → R) (q : List Nat) :
    prod (fun i => f i * g i) q = prod f q * prod g q := by
  induction q with
  | nil => exact (one_mul _).symm
  | cons i q ih =>
    rw [prod, prod, prod, ih]
    grind

theorem product_fold (f : Nat → R) (q : List Nat) (z : R) :
    q.foldr (fun j b => f j * b) z = prod f q * z := by
  induction q with
  | nil => exact (one_mul _).symm
  | cons i q ih => rw [List.foldr_cons, ih, prod, mul_assoc]

/-- Full product identity for an arbitrary rank and arbitrary labels.
    The coefficient is the product of all pair differences in characteristic two. -/
theorem full_product (ct : ∀ x : R, x + x = 0) (a : Nat → R)
    {e : List R} (sq : Sq e) (q : List Nat) (len : q.length = e.length) :
    prod (fun i => form e (a i)) q = vandermondeProduct a q * vol e := by
  induction q generalizing e with
  | nil =>
    have he : e = [] := List.eq_nil_of_length_eq_zero len.symm
    subst e
    exact (one_mul _).symm
  | cons i q ih =>
    cases e with
    | nil => simp at len
    | cons x e =>
      have hs : Sq e := fun u hu => sq u (by simp [hu])
      let f := fun j => a i + a j
      let g := fun j => form (tri (a i) e) (a j)
      let z := form (x :: e) (a i)
      have step : ∀ j, z * form (x :: e) (a j) = z * (f j * g j) := by
        intro j
        rw [eliminate ct x (a i) (a j), left_distrib]
        change z * z + z * (f j * g j) = _
        have hz : z * z = 0 := form_square ct sq (a i)
        rw [hz, add_comm, add_zero]
      have lower := ih (tri_sq ct hs (a i)) (by simpa [tri_length] using len)
      have volume : z * vol (tri (a i) e) = vol (x :: e) :=
        tri_vol sq (a i)
      rw [prod, prod_under z _ (fun j => f j * g j) q step, multiply_out f g q]
      change prod g q = _ at lower
      rw [lower, vandermondeProduct, product_fold f, ← volume]
      grind

end DualColoring.Projection
