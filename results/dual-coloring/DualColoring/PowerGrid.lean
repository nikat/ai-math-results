import DualColoring.Interpolation
import DualColoring.Field

/-!
# Exact finite grid bound for sparse multivariate polynomials

An occurrence in a sparse list is an exponent vector and a coefficient.
Repeated keys are allowed and add before testing for nonvanishing.
The proof counts complete independent assignments.
-/

namespace DualColoring.Grid
open Lean.Grind Lean.Grind.Semiring Lean.Grind.CommSemiring
open Circuit Projection Detection

abbrev Sparse (F : Type) := List (List Nat × F)

variable {F : Type} [Field F]

def monomial : List Nat → List F → F
  | i :: is, x :: xs => x^i * monomial is xs
  | _, _ => 1

def evaluate (p : Sparse F) (xs : List F) :=
  Circuit.total p fun z => monomial z.1 xs * z.2

def coeff (p : Sparse F) (e : List Nat) :=
  Circuit.total p fun z => if z.1 = e then z.2 else 0

def Bounded (p : Sparse F) (n d : Nat) : Prop :=
  ∀ z ∈ p, z.1.length = n ∧ z.1.sum ≤ d

def Nonzero (p : Sparse F) : Prop := ∃ e, coeff p e ≠ 0

def slice (p : Sparse F) (i : Nat) : Sparse F :=
  (p.filter fun z => z.1.head? == some i).map fun z => (z.1.tail,z.2)

theorem coeff_slice (p : Sparse F) (i : Nat) (e : List Nat) :
    coeff (slice p i) e = coeff p (i::e) := by
  induction p with
  | nil => rfl
  | cons z p ih =>
    rcases z with ⟨_|⟨j,js⟩,a⟩
    · simp [slice,coeff,Circuit.total] at ih ⊢
      rw [ih,add_comm,add_zero]
    · by_cases he : i=j
      · subst j
        simp [slice,coeff,Circuit.total] at ih ⊢
        rw [ih]
      · simp [slice,coeff,Circuit.total,Ne.symm he] at ih ⊢
        rw [ih,add_comm,add_zero]

omit [Field F] in
theorem bound_slice {p : Sparse F} {n d : Nat} (h : Bounded p (n+1) d) (i : Nat) :
    Bounded (slice p i) n (d-i) := by
  intro z hz
  obtain ⟨⟨l,a⟩,hm,rfl⟩ := List.mem_map.mp hz
  obtain ⟨hm,hi⟩ := List.mem_filter.mp hm
  have hb := h _ hm
  cases l with
  | nil => simp at hi
  | cons j js =>
    simp at hi hb ⊢
    omega

theorem key_mem {p : Sparse F} {e : List Nat} (h : coeff p e ≠ 0) :
    ∃ c, (e,c) ∈ p := by
  induction p with
  | nil => exact False.elim (h rfl)
  | cons z p ih =>
    rcases z with ⟨l,a⟩
    by_cases he : l=e
    · exact ⟨a,by simp [he]⟩
    rw [coeff,Circuit.total,ite_eq_right he,add_comm,add_zero] at h
    obtain ⟨c,hc⟩ := ih h
    exact ⟨c,List.mem_cons_of_mem _ hc⟩

def vector : Nat → (Nat → F) → List F
  | 0, _ => []
  | n+1, f => f 0 :: vector n (fun i => f (i+1))

omit [Field F] in
theorem vector_len (n : Nat) (f : Nat → F) : (vector n f).length = n := by
  induction n generalizing f <;> simp [vector, *]

omit [Field F] in
theorem vector_get (n : Nat) (f : Nat → F) (i : Nat) (hi : i < n) :
    (vector n f)[i]? = some (f i) := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih _ _ (by omega)

theorem vector_zero (n : Nat) (x : F) : form (vector n (fun _ => 0)) x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [vector,form,ih,mul_zero,add_zero]

theorem vector_add (n : Nat) (f g : Nat → F) (x : F) :
    form (vector n (fun i => f i + g i)) x =
      form (vector n f) x + form (vector n g) x := by
  induction n generalizing f g with
  | zero => simp [form,vector,add_zero]
  | succ n ih =>
    rw [vector,vector,vector,form,form,form,ih (fun i => f (i+1)) (fun i => g (i+1))]
    grind

theorem vector_one (n i : Nat) (hi : i < n) (x c : F) :
    form (vector n (fun j => if i=j then c else 0)) x = x^i*c := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [vector,form,Nat.zero_ne_add_one,↓reduceIte,
        vector_zero,mul_zero,add_zero,pow_zero,one_mul]
    | succ i =>
      simp only [vector,form,Nat.succ_ne_zero,Nat.succ.injEq,↓reduceIte,
        ih _ (Nat.lt_of_succ_lt_succ hi),pow_succ]
      grind


theorem decompose {p : Sparse F} {n d : Nat} (h : Bounded p (n+1) d)
    (x : F) (xs : List F) :
    evaluate p (x::xs) =
      form (vector (d+1) (fun i => evaluate (slice p i) xs)) x := by
  induction p with
  | nil => exact (vector_zero (d+1) x).symm
  | cons z p ih =>
    have hz := h z (List.mem_cons_self ..)
    have ht := ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm))
    rcases z with ⟨_|⟨j,js⟩,a⟩
    · simp at hz
    simp only [List.sum_cons] at hz
    have e (i : Nat) : evaluate (slice (((j::js),a)::p) i) xs =
        (if j=i then monomial js xs * a else 0) + evaluate (slice p i) xs := by
      by_cases eq : j=i
      · subst j; simp [slice,evaluate,Circuit.total]
      · simp [slice,evaluate,eq]
        rw [add_comm,add_zero]
    have step : evaluate (((j::js),a)::p) (x::xs) =
        x^j*(monomial js xs * a) + evaluate p (x::xs) := by
      rw [evaluate,Circuit.total,monomial,mul_assoc]; rfl
    simp only [e]
    rw [step,ht,vector_add _ (fun i => if j=i then monomial js xs * a else 0)
      (fun i => evaluate (slice p i) xs), vector_one _ _ (by omega)]

theorem base_eval {p : Sparse F} {d : Nat} (h : Bounded p 0 d) (xs : List F) :
    evaluate p xs = coeff p [] := by
  apply Circuit.total_congr
  intro z hz
  have e := List.eq_nil_of_length_eq_zero (h z hz).1
  cases xs <;> simp only [e, monomial, one_mul, ↓reduceIte]

theorem eval_zero {p : Sparse F} {n d : Nat} (h : Bounded p n d) (hn : ¬ Nonzero p)
    (xs : List F) (len : xs.length=n) : evaluate p xs = 0 := by
  induction n generalizing p xs d with
  | zero =>
    rw [base_eval h xs]
    exact Classical.byContradiction fun e => hn ⟨[],e⟩
  | succ n ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      have e (i : Nat) : evaluate (slice p i) xs = 0 := by
        apply ih (bound_slice h i) _ _ (Nat.succ.inj len)
        rintro ⟨l,ne⟩
        rw [coeff_slice] at ne
        exact hn ⟨i::l,ne⟩
      rw [decompose h]
      simp only [e,vector_zero]

theorem largest (P : Nat → Prop) (d : Nat) (w : ∃ i, i ≤ d ∧ P i) :
    ∃ i, i ≤ d ∧ P i ∧ ∀ j, i < j → j ≤ d → ¬ P j := by
  induction d with
  | zero =>
    obtain ⟨i,h,hp⟩ := w
    exact ⟨i,h,hp,by intros; omega⟩
  | succ d ih =>
    by_cases h : P (d+1)
    · exact ⟨d+1,Nat.le_refl _,h,by intros; omega⟩
    obtain ⟨i,hi,hp⟩ := w
    obtain ⟨r,hr,good,max⟩ := ih ⟨i,by
      by_cases e : i = d+1
      · exact False.elim (h (e ▸ hp))
      omega,hp⟩
    refine ⟨r,by omega,good,?_⟩
    intro j hj hj'
    by_cases e : j = d+1
    · exact e.symm ▸ h
    exact max j hj (by omega)

theorem leading {p : Sparse F} {n d : Nat} (h : Bounded p (n+1) d)
    (nz : Nonzero p) :
    ∃ r, r ≤ d ∧ Nonzero (slice p r) ∧
      ∀ j, r < j → j ≤ d → ¬ Nonzero (slice p j) := by
  apply largest
  obtain ⟨e,hc⟩ := nz
  obtain ⟨a,ha⟩ := key_mem hc
  have hb := h _ ha
  cases e with
  | nil => simp at hb
  | cons i e =>
    simp only [List.sum_cons] at hb
    exact ⟨i,by omega,e,by rw [coeff_slice]; exact hc⟩

theorem shorten (d r : Nat) (hr : r ≤ d) (f : Nat → F)
    (zero : ∀ j, r < j → j ≤ d → f j = 0) (x : F) :
    form (vector (d+1) f) x = form (vector (r+1) f) x := by
  induction r generalizing d f with
  | zero =>
    have high : vector d (fun i => f (i+1)) = vector d (fun _ => 0) := by
      apply List.ext_getElem?; intro j
      by_cases hj : j<d
      · rw [vector_get _ _ _ hj,vector_get _ _ _ hj,zero _ (by omega) (by omega)]
      · rw [List.getElem?_eq_none (by rw [vector_len]; omega),
          List.getElem?_eq_none (by rw [vector_len]; omega)]
    rw [vector, form, high, vector_zero, vector, vector, form, form]
  | succ r ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [vector,form,vector,form]
      exact congrArg (fun z => f 0 + x*z)
        (ih d (by omega) (fun i => f (i+1)) (fun j lo hi => zero _ (by omega) (by omega)))


variable [DecidableEq F] (ct : ∀ x : F, x+x=0)

include ct in
theorem roots (values : List F) (nd : values.Nodup) (f : Nat → F) (r : Nat) (nz : f r ≠ 0) :
    (values.countP fun x => decide (form (vector (r+1) f) x = 0)) ≤ r := by
  rw [List.countP_eq_length_filter]
  let test := fun x => decide (form (vector (r+1) f) x = 0)
  let us := (values.filter test).take (r+1)
  by_cases h : (values.filter test).length ≤ r
  · exact h
  have hu : us.length = r+1 := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
  have hd : us.Nodup := (nd.sublist List.filter_sublist).sublist (List.take_sublist _ _)
  have eq : us.map (fun x => form (vector (r+1) f) (id x)) =
      us.map (fun x => form (vector (r+1) (fun _ => 0)) (id x)) := by
    apply List.map_congr_left
    intro x hx
    rw [vector_zero]
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hx)).2
  have e := Interpolation.unisolvent (F := F) (R := F) id rfl (by intros; rfl)
    (by intros; rfl) ct ct hd ((vector_len _ _).trans hu.symm)
    ((vector_len _ _).trans hu.symm) eq
  have at_r := congrArg (fun xs : List F => xs[r]?) e
  simp only [vector_get _ _ _ (Nat.lt_succ_self r), Option.some.injEq] at at_r
  exact False.elim (nz at_r)

omit [Field F] [DecidableEq F] in
theorem assignment_length {values xs : List F} {n : Nat}
    (h : xs ∈ assignments values n) : xs.length = n := by
  induction n generalizing xs with
  | zero => simp [assignments] at h; rw [h]; rfl
  | succ n ih =>
    obtain ⟨l,hm,hx⟩ := List.mem_flatMap.mp h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hx
    rw [List.length_cons,ih hm]

theorem grid_sum {α β : Type} (l : List α) (g : α → List β) (bad : α → Bool)
    (test : β → Bool) (q r : Nat) (bound : ∀ x ∈ l,
      (g x).countP test ≤ r + (if bad x then q else 0)) :
    (l.flatMap g).countP test ≤ l.length * r + l.countP bad * q := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have a := bound x (List.mem_cons_self ..)
    have b := ih (fun y hy => bound y (List.mem_cons_of_mem _ hy))
    rw [List.flatMap_cons,List.countP_append,List.length_cons,Nat.succ_mul,
      List.countP_cons,Nat.add_mul]
    cases h : bad x <;> simp [h] at a ⊢ <;> omega

def misses (values : List F) (n : Nat) (p : Sparse F) : Nat :=
  (assignments values n).countP fun xs => decide (evaluate p xs = 0)

include ct in
theorem finite_grid (values : List F) (nd : values.Nodup)
    {p : Sparse F} {n d : Nat} (h : Bounded p n d) (nz : Nonzero p) :
    misses values n p * values.length ≤ values.length ^ n * d := by
  induction n generalizing p d with
  | zero =>
    obtain ⟨e,he⟩ := nz
    obtain ⟨a,ha⟩ := key_mem he
    have len : e.length = 0 := (h _ ha).1
    have hn : evaluate p [] ≠ 0 := by
      rw [base_eval h, ← List.eq_nil_of_length_eq_zero len]
      exact he
    have z : misses values 0 p = 0 := by
      rw [misses,assignments,List.countP_singleton,ite_eq_right (fun e => hn (of_decide_eq_true e))]
    rw [z,Nat.zero_mul]
    omega
  | succ n ih =>
    obtain ⟨r,hr,good,max⟩ := leading h nz
    have prev := ih (bound_slice h r) good
    let bad := fun xs => decide (evaluate (slice p r) xs = 0)
    let test := fun xs => decide (evaluate p xs = 0)
    have per (xs : List F) (hx : xs ∈ assignments values n) :
        (values.map (·::xs)).countP test ≤ r + (if bad xs then values.length else 0) := by
      rw [List.countP_map]
      by_cases e : bad xs = true
      · rw [ite_eq_left e]
        exact Nat.le_trans List.countP_le_length (by omega)
      rw [ite_eq_right e,Nat.add_zero]
      let f := fun j => evaluate (slice p j) xs
      have zero (j : Nat) (lo : r < j) (hi : j ≤ d) : f j = 0 :=
        eval_zero (bound_slice h j) (max j lo hi) xs (assignment_length hx)
      have eq : (test ∘ (·::xs)) = fun x => decide (form (vector (r+1) f) x = 0) := by
        funext x
        simp only [Function.comp_apply,test,decompose h]
        rw [shorten d r hr f zero]
      rw [eq]
      exact roots ct values nd f r (fun he => e (decide_eq_true he))
    have step := grid_sum (assignments values n) (fun xs => values.map (·::xs))
      bad test values.length r per
    rw [assignments_length] at step
    change misses values (n+1) p ≤ values.length^n*r + misses values n (slice p r)*values.length at step
    have bound : misses values (n+1) p ≤ values.length^n*d := by
      apply Nat.le_trans step
      apply Nat.le_trans (Nat.add_le_add_left prev _)
      rw [← Nat.mul_add,Nat.add_sub_of_le hr]
      exact Nat.le_refl _
    rw [Nat.pow_succ, Nat.mul_right_comm _ values.length d]
    exact Nat.mul_le_mul_right _ bound

include ct in
theorem strict (values : List F) (nd : values.Nodup)
    {p : Sparse F} {n d : Nat} (h : Bounded p n d) (nz : Nonzero p)
    (wide : 128*d < values.length) :
    128 * misses values n p < values.length ^ n := by
  have count := finite_grid ct values nd h nz
  have scale := Nat.mul_lt_mul_of_pos_left wide (Nat.pow_pos (n := n) (by omega : 0 < values.length))
  apply Nat.lt_of_mul_lt_mul_right (a := values.length)
  rw [Nat.mul_assoc]
  rw [Nat.mul_left_comm] at scale
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ count) scale

end DualColoring.Grid
