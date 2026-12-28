import DualColoring.Move

/-!
# Compiling Vandermonde evaluation and interpolation into row instructions

For a pivot a, a bottom-up adjacent sweep computes all suffix evaluations
at a. Recursion on the tail and one pivot-to-tail sweep then recover all
requested values by the characteristic-two elimination identity. In the
opposite direction the pivot sweep computes divided differences and the
top-down adjacent sweep implements the polynomial shift.

All offsets are absolute row indices. A continuation avoids copying the
recursive program. At each pivot with s remaining points, the compiler
emits exactly s adjacent and s pivot instructions. Its only scalar inverses
are taken in the coefficient field.
-/

namespace DualColoring.Square.Move
open Lean.Grind Lean.Grind.Semiring Lean.Grind.CommSemiring
open Projection Interpolation

variable {F R : Type} [Field F] [CommSemiring R]

def adjacent (a : F) (i : Nat) : Nat → List (Move F)
  | 0 => []
  | n + 1 => ⟨i, i+1, 1, a⟩ :: adjacent a (i+1) n

def pivot (w : F → F × F) (j i : Nat) : List F → List (Move F)
  | [] => []
  | u :: us =>
    let (c, d) := w u
    ⟨i, j, c, d⟩ :: pivot w j (i+1) us

def divide (a u : F) : F × F :=
  let s := (a+u)⁻¹
  (s,s)

def merge (a u : F) : F × F := (a+u,1)

def compile (forward : Bool) (i : Nat) :
    List F → List (Move F) → List (Move F)
  | [], tail => tail
  | a :: us, tail =>
    let near := adjacent a i us.length
    if forward then
      pivot (divide a) i (i+1) us ++ compile forward (i+1) us (near ++ tail)
    else
      near.reverse ++ compile forward (i+1) us (pivot (merge a) i (i+1) us ++ tail)

def fwd (us : List F) := compile true 0 us []
def bwd (us : List F) := compile false 0 us []

private theorem adjacent_length (a : F) (i n : Nat) :
    (adjacent a i n).length = n := by
  induction n generalizing i <;> simp [adjacent, *]

omit [Field F] in
private theorem pivot_length (w : F → F × F) (j i : Nat) (us : List F) :
    (pivot w j i us).length = us.length := by
  induction us generalizing i <;> simp [pivot, *]

theorem compile_length (d : Bool) (i : Nat) (us : List F) (tail : List (Move F)) :
    (compile d i us tail).length = us.length * (us.length - 1) + tail.length := by
  induction us generalizing i tail with
  | nil => simp [compile]
  | cons a us ih =>
    have h : us.length * (us.length - 1) + us.length = us.length * us.length := by
      cases us.length <;> simp [Nat.mul_succ]
    cases d <;> simp only [compile, Bool.false_eq_true, ↓reduceIte, List.length_append,
        ih, adjacent_length, pivot_length, List.length_reverse, List.length_cons,
        Nat.add_sub_cancel, Nat.succ_mul] <;> omega

theorem fwd_length (us : List F) : (fwd us).length = us.length * (us.length - 1) := by
  simp [fwd, compile_length]

theorem bwd_length (us : List F) : (bwd us).length = us.length * (us.length - 1) := by
  simp [bwd, compile_length]

private theorem adjacent_bounds (a : F) (i n : Nat) (m : Move F)
    (h : m ∈ adjacent a i n) :
    m.i < i+n+1 ∧ m.j < i+n+1 := by
  induction n generalizing i with
  | zero => simp [adjacent] at h
  | succ n ih =>
    rw [adjacent] at h
    rcases List.mem_cons.mp h with rfl | hm
    · simp <;> omega
    · have hh := ih (i+1) hm
      omega

omit [Field F] in
private theorem pivot_bounds (w : F → F × F) (j i : Nat) (us : List F)
    (m : Move F) (h : m ∈ pivot w j i us) : m.i < i+us.length ∧ m.j = j := by
  induction us generalizing i with
  | nil => simp [pivot] at h
  | cons u us ih =>
    simp only [pivot, List.mem_cons] at h
    rcases h with rfl | hm
    · simp
    · obtain ⟨hi,hj⟩ := ih (i+1) hm
      exact ⟨by simp only [List.length_cons]; omega, hj⟩

private theorem compile_bounds (d : Bool) (i : Nat) (us : List F)
    (tail : List (Move F)) (m : Move F) (h : m ∈ compile d i us tail) :
    m ∈ tail ∨ (m.i < i+us.length ∧ m.j < i+us.length) := by
  induction us generalizing i tail with
  | nil => exact .inl h
  | cons a us ih =>
    simp only [List.length_cons]
    have near (hm : m ∈ adjacent a i us.length) := adjacent_bounds a i us.length m hm
    have piv (w : F → F × F) (hm : m ∈ pivot w i (i+1) us) :=
      pivot_bounds w i (i+1) us m hm
    cases d with
    | true =>
      simp only [compile, ↓reduceIte, List.mem_append] at h
      rcases h with hm|hm
      · have := piv _ hm
        omega
      · rcases ih _ _ hm with hin|hin
        · rcases List.mem_append.mp hin with hh|hh
          · have := near hh
            omega
          · exact .inl hh
        · omega
    | false =>
      simp only [compile, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_reverse] at h
      rcases h with hm|hm
      · have := near hm
        omega
      · rcases ih _ _ hm with hin|hin
        · rcases List.mem_append.mp hin with hh|hh
          · have := piv _ hh
            omega
          · exact .inl hh
        · omega

theorem fwd_bounds (us : List F) (m : Move F) (h : m ∈ fwd us) :
    m.i < us.length ∧ m.j < us.length := by
  simpa using compile_bounds true 0 us [] m h

theorem bwd_bounds (us : List F) (m : Move F) (h : m ∈ bwd us) :
    m.i < us.length ∧ m.j < us.length := by
  simpa using compile_bounds false 0 us [] m h

private theorem adjacent_step (b : F → R) (b1 : b 1 = 1)
    (a : F) (p : List R) (x y : R) (ys : List R) :
    step b ⟨p.length, p.length+1, 1, a⟩ (p ++ x :: y :: ys) =
      p ++ (x + b a * y) :: y :: ys := by
  simp only [step, List.getElem?_append_right (Nat.le_refl p.length),
    List.getElem?_append_right (Nat.le_succ p.length), List.set_append_right _ _ (Nat.le_refl _),
    Nat.succ_sub (Nat.le_refl p.length), Nat.sub_self, b1, one_mul]
  rfl

private theorem run_adjacent (b : F → R) (b1 : b 1 = 1)
    (a : F) (p : List R) (x : R) (ys : List R) :
    run b (adjacent a p.length ys.length) (p ++ x :: ys) =
      p ++ shift (b a) x ys := by
  induction ys generalizing p x with
  | nil => rfl
  | cons y ys ih =>
    rw [List.length_cons, adjacent, run, adjacent_step b b1, shift]
    simpa only [List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append] using ih (p ++ [x + b a * y]) y

private theorem run_reverse_adjacent (b : F → R) (b1 : b 1 = 1)
    (a : F) (p : List R) (x : R) (ys : List R) :
    run b (adjacent a p.length ys.length).reverse (p ++ x :: ys) =
      p ++ tri (b a) (x :: ys) := by
  induction ys generalizing p x with
  | nil => simp [tri, form, adjacent, run, mul_zero, add_zero]
  | cons y ys ih =>
    have h := ih (p ++ [x]) y
    simp only [List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append] at h
    rw [List.length_cons, adjacent, List.reverse_cons, run_append, h, run, tri, adjacent_step b b1]
    rfl

omit [Field F] in
private theorem pivot_step (b : F → R) (p q : List R)
    (x y : R) (ys : List R) (c d : F) :
    step b ⟨p.length + (q.length + 1), p.length, c, d⟩
      (p ++ x :: (q ++ y :: ys)) =
      p ++ x :: (q ++ (b c * y + b d * x) :: ys) := by
  rw [step]
  simp only [List.getElem?_append_right (Nat.le_refl p.length), Nat.sub_self]
  have h : p.length ≤ p.length + (q.length + 1) := Nat.le_add_right _ _
  rw [List.getElem?_append_right h, List.set_append_right _ _ h,
      Nat.add_sub_cancel_left, List.getElem?_cons_succ, List.set_cons_succ,
      List.getElem?_append_right (Nat.le_refl q.length),
      List.set_append_right _ _ (Nat.le_refl q.length), Nat.sub_self]
  rfl

private theorem run_divide (b : F → R)
    (a : F) (p q : List R) (x : R) (us : List F) (ys : List R)
    (len : ys.length = us.length) :
    run b (pivot (divide a) p.length (p.length + (q.length + 1)) us)
      (p ++ x :: (q ++ ys)) =
      p ++ x :: (q ++ differences b a x us ys) := by
  induction us generalizing q ys with
  | nil =>
    cases ys
    · rfl
    · simp at len
  | cons u us ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      rw [pivot, run, pivot_step, differences]
      have h := ih (q ++ [b (a+u)⁻¹ * (y+x)]) ys (Nat.succ.inj len)
      simp only [List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append, Nat.add_assoc] at h
      simpa only [divide, left_distrib, Nat.add_assoc] using h

private theorem run_merge (b : F → R) (b1 : b 1 = 1)
    (ba : ∀ x y, b (x+y) = b x + b y) (ct : ∀ x : R, x + x = 0)
    (a : F) (p q : List R) (x : R) (us : List F) (ys : List R) :
    run b (pivot (merge a) p.length (p.length + (q.length + 1)) us)
      (p ++ form (x :: ys) (b a) ::
        (q ++ us.map (fun u => form (tri (b a) ys) (b u)))) =
      p ++ form (x :: ys) (b a) :: (q ++ us.map (fun u => form (x :: ys) (b u))) := by
  induction us generalizing q with
  | nil => rfl
  | cons u us ih =>
    rw [pivot, List.map_cons, run, pivot_step, List.map_cons]
    have h := ih (q ++ [form (x :: ys) (b u)])
    simp only [List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append, Nat.add_assoc] at h
    have hrow : b (a+u) * form (tri (b a) ys) (b u) + b 1 * form (x :: ys) (b a) =
        form (x :: ys) (b u) := by
      rw [ba, b1, one_mul, add_comm, ← Projection.eliminate ct x (b a) (b u)]
    simpa only [merge, hrow, Nat.add_assoc] using h

private theorem diff_length (b : F → R) (a : F) (x : R) {us : List F} {ys : List R}
    (len : ys.length = us.length) :
    (differences b a x us ys).length = us.length := by
  induction us generalizing ys with
  | nil => cases ys <;> rfl
  | cons u us ih =>
    cases ys with
    | nil => simp at len
    | cons y ys => rw [differences, List.length_cons, ih (Nat.succ.inj len), List.length_cons]

theorem run_compile_fwd (b : F → R) (b1 : b 1 = 1)
    (p : List R) (us : List F) (es : List R) (tail : List (Move F))
    (len : es.length = us.length) :
    run b (compile true p.length us tail) (p ++ es) =
      run b tail (p ++ interpolate b us es) := by
  induction us generalizing p es tail with
  | nil =>
    have h : es = [] := List.eq_nil_of_length_eq_zero len
    subst es
    rfl
  | cons a us ih =>
    cases es with
    | nil => simp at len
    | cons x ys =>
      have len' := Nat.succ.inj len
      have next := diff_length b a x len'
      have hi := ih (p ++ [x]) _ (adjacent a p.length us.length ++ tail) next
      simp only [List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append] at hi
      have hd := run_divide b a p [] x us ys len'
      have ha := run_adjacent b b1 a p x (interpolate b us (differences b a x us ys))
      rw [interpolate_length b next] at ha
      simp only [compile, ↓reduceIte, run_append, interpolate]
      simp only [List.nil_append, List.length_nil, Nat.zero_add] at hd
      rw [hd, hi, run_append, ha]

theorem run_compile_bwd (b : F → R) (b1 : b 1 = 1)
    (ba : ∀ x y, b (x+y) = b x + b y) (ct : ∀ x : R, x + x = 0)
    (p : List R) (us : List F) (es : List R) (tail : List (Move F))
    (len : es.length = us.length) :
    run b (compile false p.length us tail) (p ++ es) =
      run b tail (p ++ us.map (fun u => form es (b u))) := by
  induction us generalizing p es tail with
  | nil =>
    have h : es = [] := List.eq_nil_of_length_eq_zero len
    subst es
    rfl
  | cons a us ih =>
    cases es with
    | nil => simp at len
    | cons x ys =>
      have len' := Nat.succ.inj len
      have next := (tri_length (b a) ys).trans len'
      have hi := ih (p ++ [form (x :: ys) (b a)]) _
        (pivot (merge a) p.length (p.length+1) us ++ tail) next
      simp only [List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append] at hi
      have hm := run_merge b b1 ba ct a p [] x us ys
      have ha := run_reverse_adjacent b b1 a p x ys
      rw [len'] at ha
      simp only [compile, Bool.false_eq_true, ↓reduceIte, run_append, List.map_cons]
      simp only [List.nil_append, List.length_nil, Nat.zero_add] at hm
      rw [ha, tri, hi, run_append, hm]

variable {M : Model F R} {us : List F}

theorem run_fwd (M : Model F R) (len : M.e.length = us.length) :
    run M.emb (fwd us) M.e = interpolate M.emb us M.e :=
  run_compile_fwd M.emb M.one [] us M.e [] len

theorem run_bwd (M : Model F R) (len : M.e.length = us.length) :
    run M.emb (bwd us) M.e = forms M us :=
  run_compile_bwd M.emb M.one M.add M.ct [] us M.e [] len

theorem apply_fwd (A : Free M) (len : M.e.length = us.length) :
    apply A (fwd us) = (A.forward len).run :=
  apply_eq A _ _ (run_fwd M len)

theorem apply_bwd (A : Free M) (len : M.e.length = us.length) :
    apply A (bwd us) = (A.backward len).run :=
  apply_eq A _ _ (run_bwd M len)

end DualColoring.Square.Move
