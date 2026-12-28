import DualColoring.Projection

/-!
# Interpolation of algebra-valued polynomials

Evaluation at distinct scalar points is invertible, even when the
coefficient algebra has zero divisors. The only inverses computed are
in the scalar field. Interpolation preserves square-zero coefficients.
-/

namespace DualColoring.Interpolation
open Lean.Grind Lean.Grind.Semiring Lean.Grind.CommSemiring
open Projection

variable {F R : Type} [Field F] [CommSemiring R]

/-- Coefficients of y + (X + x) Q(X) in ascending degree order. -/
def shift (x : R) : R → List R → List R
  | y, [] => [y]
  | y, z :: zs => (y + x * z) :: shift x z zs

/-- Values required from Q at each remaining point. -/
def differences (b : F → R) (x : F) (y : R) : List F → List R → List R
  | u :: us, z :: zs => b (x + u)⁻¹ * (z + y) :: differences b x y us zs
  | _, _ => []

/-- Compute the coefficients from values given in the order of the points.
Lengths must agree for the interpolation guarantees. -/
def interpolate (b : F → R) : List F → List R → List R
  | u :: us, y :: ys =>
    shift (b u) y (interpolate b us (differences b u y us ys))
  | _, _ => []

private theorem shift_length (x y : R) (p : List R) :
    (shift x y p).length = p.length + 1 := by
  induction p generalizing y <;> simp [shift, *]

private theorem differences_length (b : F → R) (x : F) (y : R)
    (us : List F) (ys : List R) (len : ys.length = us.length) :
    (differences b x y us ys).length = us.length := by
  induction us generalizing ys with
  | nil => cases ys <;> rfl
  | cons u us ih =>
    cases ys with
    | nil => simp at len
    | cons z zs => simp [differences, ih zs (Nat.succ.inj len)]

theorem interpolate_length (b : F → R) {us : List F} {es : List R}
    (len : es.length = us.length) :
    (interpolate b us es).length = us.length := by
  induction us generalizing es with
  | nil => cases es <;> rfl
  | cons u us ih =>
    cases es with
    | nil => simp at len
    | cons y ys =>
      rw [interpolate, shift_length, ih (differences_length b u y us ys (Nat.succ.inj len))]
      rfl

private theorem shift_eval (x y z : R) (p : List R) :
    form (shift x y p) z = y + (x + z) * form p z := by
  induction p generalizing y with
  | nil => simp [shift, form, mul_zero]
  | cons r rs ih =>
    rw [shift, form, ih, form]
    grind

private theorem shift_tri (ct : ∀ x : R, x + x = 0) (x y : R) (p : List R) :
    shift x (form (y :: p) x) (tri x p) = y :: p := by
  induction p generalizing y with
  | nil => simp [form, tri, shift, mul_zero, add_zero]
  | cons u us ih =>
    rw [tri, shift, ih, form, add_assoc, ct, add_zero]

private theorem sq_sum (ct : ∀ x : R, x + x = 0) {x y : R} (a : R)
    (hx : x * x = 0) (hy : y * y = 0) : (x + a * y) * (x + a * y) = 0 := by
  have h : a * y * (a * y) = a * a * (y * y) := by grind
  rw [Circuit.sq_add ct, h, hy, mul_zero, hx, add_zero]

private theorem shift_sq (ct : ∀ x : R, x + x = 0) (x y : R) (p : List R)
    (hy : y * y = 0) (hp : Sq p) : Sq (shift x y p) := by
  induction p generalizing y with
  | nil => simp [Sq, shift, hy]
  | cons z zs ih =>
    rw [shift]
    have hz := hp z (by simp)
    intro w hw
    rcases List.mem_cons.mp hw with rfl | h
    · exact sq_sum ct x hy hz
    · exact ih z hz (fun i hi => hp i (by simp [hi])) w h

private theorem differences_sq (b : F → R) (ct : ∀ x : R, x + x = 0)
    (x : F) (y : R) (us : List F) (ys : List R)
    (hy : y * y = 0) (sq : Sq ys) : Sq (differences b x y us ys) := by
  induction us generalizing ys with
  | nil => cases ys <;> simp [differences, Sq]
  | cons u us ih =>
    cases ys with
    | nil => simp [differences, Sq]
    | cons z zs =>
      rw [differences]
      intro w hw
      rcases List.mem_cons.mp hw with rfl | h
      · have hs : (z + y) * (z + y) = 0 := by
          rw [Circuit.sq_add ct, sq z (by simp), hy, add_zero]
        generalize b (x + u)⁻¹ = a
        calc
          _ = a * a * ((z + y) * (z + y)) := by grind
          _ = 0 := by rw [hs, mul_zero]
      · exact ih zs (fun i hi => sq i (by simp [hi])) w h

theorem interpolate_sq (b : F → R) (ct : ∀ x : R, x + x = 0)
    {us : List F} {es : List R} (sq : Sq es) : Sq (interpolate b us es) := by
  induction us generalizing es with
  | nil => cases es <;> simp [interpolate, Sq]
  | cons u us ih =>
    cases es with
    | nil => simp [interpolate, Sq]
    | cons y ys =>
      rw [interpolate]
      have hy := sq y (by simp)
      exact shift_sq ct _ _ _ hy
        (ih (differences_sq b ct u y us ys hy (fun i hi => sq i (by simp [hi]))))

variable (b : F → R) (b1 : b 1 = 1)
    (ba : ∀ x y, b (x+y) = b x + b y) (bm : ∀ x y, b (x*y) = b x * b y)
    (ct : ∀ x : R, x + x = 0) (cf : ∀ x : F, x + x = 0)

private theorem sum_ne {x u : F} (cf : ∀ x : F, x + x = 0) (h : x ≠ u) : x + u ≠ 0 := by
  intro he
  have hh := congrArg (· + u) (he.trans (cf u).symm)
  simp only [add_assoc, cf, add_zero] at hh
  exact h (hh.trans ((add_comm _ _).trans (add_zero u)))

private theorem undo_scale {x u : F} (z y : R) (h : x ≠ u)
    (b1 : b 1 = 1) (ba : ∀ x y, b (x+y) = b x + b y)
    (bm : ∀ x y, b (x*y) = b x * b y) (ct : ∀ x : R, x + x = 0)
    (cf : ∀ x : F, x + x = 0) :
    b (x + u)⁻¹ * (y + (b x + b u) * z + y) = z := by
  have h1 : y + (b x + b u) * z + y = (b x + b u) * z + (y + y) := by grind
  rw [h1, ct, add_zero, ← ba, ← mul_assoc, ← bm, Field.inv_mul_cancel (sum_ne cf h),
      b1, one_mul]

private theorem undo_div {x u : F} (z y : R) (h : x ≠ u)
    (b1 : b 1 = 1) (ba : ∀ x y, b (x+y) = b x + b y)
    (bm : ∀ x y, b (x*y) = b x * b y) (ct : ∀ x : R, x + x = 0)
    (cf : ∀ x : F, x + x = 0) :
    y + (b x + b u) * (b (x + u)⁻¹ * (z + y)) = z := by
  rw [← ba, ← mul_assoc, ← bm, Field.mul_inv_cancel (sum_ne cf h),
      b1, one_mul, add_comm y, add_assoc, ct, add_zero]

include b1 ba bm ct cf

private theorem differences_eval (x : F) (y : R) (p : List R)
    (us : List F) (hn : x ∉ us) :
    differences b x (form (y :: p) (b x)) us (us.map (fun u => form (y :: p) (b u))) =
      us.map (fun u => form (tri (b x) p) (b u)) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    obtain ⟨ne, nm⟩ := by simpa using hn
    rw [List.map_cons, differences, List.map_cons, ih nm]
    rw [Projection.eliminate ct y (b x) (b u) p, undo_scale b _ _ ne b1 ba bm ct cf]

private theorem eval_shift_of_differences (x : F) (y : R) (p : List R)
    {us : List F} {ys : List R} (hn : x ∉ us) (len : ys.length = us.length)
    (h : us.map (fun u => form p (b u)) = differences b x y us ys) :
    us.map (fun u => form (shift (b x) y p) (b u)) = ys := by
  induction us generalizing ys with
  | nil =>
    cases ys
    · rfl
    · simp at len
  | cons u us ih =>
    cases ys with
    | nil => simp at len
    | cons z zs =>
      obtain ⟨ne, nm⟩ := by simpa using hn
      rw [List.map_cons, differences] at h
      obtain ⟨hz, hs⟩ := List.cons.inj h
      rw [List.map_cons, ih nm (Nat.succ.inj len) hs, shift_eval, hz,
        undo_div b _ _ ne b1 ba bm ct cf]

/-- Interpolation is a left inverse to evaluation at t distinct scalar points. -/
theorem interpolate_eval {us : List F} {es : List R} (hd : us.Nodup)
    (len : es.length = us.length) :
    interpolate b us (us.map (fun u => form es (b u))) = es := by
  induction us generalizing es with
  | nil =>
    have h : es = [] := List.eq_nil_of_length_eq_zero len
    subst es
    rfl
  | cons u us ih =>
    cases es with
    | nil => simp at len
    | cons y ys =>
      obtain ⟨nm, nd⟩ := List.nodup_cons.mp hd
      have length : (tri (b u) ys).length = us.length :=
        (tri_length _ _).trans (Nat.succ.inj len)
      rw [List.map_cons, interpolate, differences_eval b b1 ba bm ct cf u y ys us nm,
        ih nd length, shift_tri ct]

/-- Evaluating the interpolated coefficients returns the targets in order. -/
theorem eval_interpolate {us : List F} {es : List R} (hd : us.Nodup)
    (len : es.length = us.length) :
    us.map (fun u => form (interpolate b us es) (b u)) = es := by
  induction us generalizing es with
  | nil =>
    have h : es = [] := List.eq_nil_of_length_eq_zero len
    subst es
    rfl
  | cons u us ih =>
    cases es with
    | nil => simp at len
    | cons y ys =>
      obtain ⟨nm, nd⟩ := List.nodup_cons.mp hd
      have hh := ih nd (differences_length b u y us ys (Nat.succ.inj len))
      rw [interpolate, List.map_cons, shift_eval, ct, zero_mul, add_zero]
      rw [eval_shift_of_differences b b1 ba bm ct cf u y _ nm (Nat.succ.inj len) hh]

/-- Evaluation at t distinct points separates all coefficient lists of length t. -/
theorem unisolvent {us : List F} {p q : List R}
    (hd : us.Nodup) (hp : p.length = us.length) (hq : q.length = us.length)
    (h : us.map (fun u => form p (b u)) = us.map (fun u => form q (b u))) : p = q := by
  exact (interpolate_eval b b1 ba bm ct cf hd hp).symm.trans
    ((congrArg (interpolate b us) h).trans (interpolate_eval b b1 ba bm ct cf hd hq))

end DualColoring.Interpolation
