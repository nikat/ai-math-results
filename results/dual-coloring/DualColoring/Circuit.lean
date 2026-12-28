import Std

/-!
# Free-root circuit and the disjoint-block recurrence

All vertices below `n` are processed in decreasing order by the specification.
The circuit itself uses only earlier roots. The accumulated weight in the
invariant can be a zero divisor. No coefficient or label is cancelled.
-/
namespace DualColoring.Circuit

open Lean.Grind
open Lean.Grind.Semiring Lean.Grind.CommSemiring

universe u
variable {R : Type u} [CommSemiring R]

/-- Nonempty options at v are lists of distinct leaves below v.
    The singleton block is always handled separately. -/
structure Choices where
  atRoot : Nat → List (List Nat)
  nonempty : ∀ v q, q ∈ atRoot v → q ≠ []
  distinct : ∀ v q, q ∈ atRoot v → q.Nodup
  earlier : ∀ v q, q ∈ atRoot v → ∀ i ∈ q, i < v

def prod (f : Nat → R) : List Nat → R
  | [] => 1
  | i :: q => f i * prod f q

def total {α : Type} (xs : List α) (f : α → R) : R :=
  match xs with
  | [] => 0
  | x :: ys => f x + total ys f

theorem prod_congr {f g : Nat → R} {q : List Nat}
    (h : ∀ i ∈ q, f i = g i) : prod f q = prod g q := by
  induction q with
  | nil => rfl
  | cons i q ih =>
    rw [prod, prod, h i (by simp), ih (fun j hj => h j (by simp [hj]))]

theorem total_congr {α : Type} {xs : List α} {f g : α → R}
    (h : ∀ x ∈ xs, f x = g x) : total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [total, total, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem mul_total {α : Type} (a : R) (xs : List α) (f : α → R) :
    a * total xs f = total xs (fun x => a * f x) := by
  induction xs with
  | nil => exact mul_zero a
  | cons x xs ih => rw [total, left_distrib, ih, total]

theorem sq_add (ct : ∀ x : R, x + x = 0) (a b : R) :
    (a + b) * (a + b) = a * a + b * b := by
  calc
    _ = (a * a + b * b) + (a * b + a * b) := by grind
    _ = _ := by rw [ct, add_zero]

theorem sq_total_zero {α : Type} (ct : ∀ x : R, x + x = 0)
    (xs : List α) (f : α → R) (h : ∀ x ∈ xs, f x * f x = 0) :
    total xs f * total xs f = 0 := by
  induction xs with
  | nil => exact zero_mul _
  | cons x xs ih =>
    rw [total, sq_add ct, h x (by simp), ih (fun y hy => h y (by simp [hy])), add_zero]

variable (C : Choices) (L : Nat → R) (y : Nat → Nat → R)

/-- A star uses one edge tag and one square-zero label at each leaf. -/
def weight (v : Nat) (q : List Nat) : R := prod (fun i => y v i * L i) q

theorem weight_factor {i : Nat} {q : List Nat} (hi : i ∈ q) (v : Nat) :
    ∃ b : R, weight L y v q = L i * b := by
  induction q with
  | nil => simp at hi
  | cons j q ih =>
    rcases List.mem_cons.mp hi with rfl | h
    · refine ⟨y v i * weight L y v q, ?_⟩
      simp only [weight, prod]
      grind
    · obtain ⟨b, hb⟩ := ih h
      refine ⟨y v j * L j * b, ?_⟩
      change y v j * L j * weight L y v q = _
      rw [hb]
      grind

/-- The unguarded mathematical recurrence, derived below from a total definition. -/
def root (v : Nat) : R :=
  1 + total (C.atRoot v) (fun q =>
    weight L y v q * prod (fun i => if _h : i < v then root i else 0) q)
termination_by v

theorem root_eq (v : Nat) :
    root C L y v = 1 + total (C.atRoot v)
      (fun q => weight L y v q * prod (root C L y) q) := by
  rw [root]
  congr 1
  apply total_congr
  intro q hq
  congr 1
  apply prod_congr
  intro i hi
  rw [dif_pos (C.earlier v q hq i hi)]

theorem root_square (ct : ∀ a : R, a + a = 0) (sq : ∀ i, L i * L i = 0) (v : Nat) :
    root C L y v * root C L y v = 1 := by
  rw [root_eq, sq_add ct, one_mul]
  have h : ∀ q ∈ C.atRoot v,
      (weight L y v q * prod (root C L y) q) * (weight L y v q * prod (root C L y) q) = 0 := by
    intro q hq
    have hn := C.nonempty v q hq
    cases q with
    | nil => exact False.elim (hn rfl)
    | cons i q =>
      obtain ⟨b, hb⟩ := weight_factor L y (i := i) (q := i :: q) (by simp) v
      rw [hb]
      generalize prod (root C L y) (i :: q) = p
      calc
        _ = (L i * L i) * (b * p * (b * p)) := by grind
        _ = 0 := by rw [sq, zero_mul]
  rw [sq_total_zero ct _ _ h, add_zero]

abbrev Live := Nat → Bool

def off (s : Live) (i : Nat) : Live := fun j => if j = i then false else s j

def erase (s : Live) : List Nat → Live
  | [] => s
  | i :: q => erase (off s i) q

theorem erase_apply (s : Live) (q : List Nat) (j : Nat) :
    erase s q j = if j ∈ q then false else s j := by
  induction q generalizing s with
  | nil => simp [erase]
  | cons i q ih =>
    simp only [erase, ih, List.mem_cons]
    unfold off
    split <;> split <;> grind

def activeProd (h : Nat → R) (s : Live) : Nat → R
  | 0 => 1
  | n + 1 => if s n then h n * activeProd h s n else activeProd h s n

theorem activeProd_congr (h : Nat → R) {s t : Live} {n : Nat}
    (hs : ∀ i, i < n → s i = t i) : activeProd h s n = activeProd h t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [activeProd, activeProd, hs n (by omega), ih (fun i hi => hs i (by omega))]

theorem off_prod (h : Nat → R) (hh : ∀ j, h j * h j = 1)
    (s : Live) {n i : Nat} (hi : i < n) (hs : s i = true) :
    h i * activeProd h s n = activeProd h (off s i) n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [activeProd, activeProd]
    by_cases e : i = n
    · subst i
      have eq : activeProd h (off s n) n = activeProd h s n :=
        activeProd_congr h (fun j hj => by simp [off, Nat.ne_of_lt hj])
      simp [off, hs, eq]
      rw [← mul_assoc, hh, one_mul]
    · have hn : off s i n = s n := by simp [off, Ne.symm e]
      rw [hn, ← ih (by omega)]
      split <;> grind

theorem erase_prod (h : Nat → R) (hh : ∀ j, h j * h j = 1)
    {s : Live} {n : Nat} {q : List Nat} (nd : q.Nodup)
    (lt : ∀ i ∈ q, i < n) (hs : ∀ i ∈ q, s i = true) :
    prod h q * activeProd h s n = activeProd h (erase s q) n := by
  induction q generalizing s with
  | nil => rw [prod, one_mul, erase]
  | cons i q ih =>
    obtain ⟨hne, hd⟩ := List.nodup_cons.mp nd
    have hs' : ∀ j ∈ q, off s i j = true := by
      intro j hj
      have ne : j ≠ i := by rintro rfl; exact hne hj
      simp [off, ne, hs j (by simp [hj])]
    rw [erase, ← ih hd (fun j hj => lt j (by simp [hj])) hs',
      ← off_prod h hh s (lt i (by simp)) (hs i (by simp)), prod]
    grind


/-- Z branches only on disjoint blocks, skipping unavailable vertices. -/
def Z : Nat → Live → R
  | 0, _ => 1
  | n + 1, s =>
      if s n then
        Z n s + total (C.atRoot n) (fun q =>
          if q.all s then weight L y n q * Z n (erase s q) else 0)
      else Z n s

/-- A branch weight annihilates every already consumed label. -/
def Guard (n : Nat) (s : Live) (a : R) : Prop :=
  ∀ i, i < n → s i = false → a * L i = 0

theorem guard_erase (sq : ∀ i, L i * L i = 0)
    {n : Nat} {s : Live} {a : R} (ha : Guard L n s a) (q : List Nat) :
    Guard L n (erase s q) (a * weight L y n q) := by
  intro i hi h
  rw [erase_apply] at h
  split at h
  next hq =>
    obtain ⟨b, hb⟩ := weight_factor L y hq n
    rw [hb]
    calc
      _ = (a * b) * (L i * L i) := by grind
      _ = 0 := by rw [sq, mul_zero]
  next =>
    calc
      _ = weight L y n q * (a * L i) := by grind
      _ = 0 := by rw [ha i hi h, mul_zero]

theorem weight_dead {n : Nat} {s : Live} {a : R} (ha : Guard L n s a)
    {q : List Nat} (hq : q ∈ C.atRoot n) (dead : ¬ q.all s = true) :
    a * weight L y n q = 0 := by
  by_cases he : ∃ i ∈ q, s i = false
  · obtain ⟨i, hi, hf⟩ := he
    obtain ⟨b, hb⟩ := weight_factor L y hi n
    rw [hb, ← mul_assoc, ha i (C.earlier n q hq i hi) hf, zero_mul]
  · exfalso
    apply dead
    apply List.all_eq_true.mpr
    intro i hi
    cases ht : s i with
    | false => exact False.elim (he ⟨i, hi, ht⟩)
    | true => rfl


/-- The state invariant. Inactive vertices below n cannot be used a second time.
    No assumption on the support or on invertibility of a is necessary. -/
theorem invariant (ct : ∀ a : R, a + a = 0) (sq : ∀ i, L i * L i = 0)
    (n : Nat) (s : Live) (a : R) (ha : Guard L n s a) :
    a * activeProd (root C L y) s n = a * Z C L y n s := by
  induction n generalizing s a with
  | zero => rfl
  | succ n ih =>
    have small : Guard L n s a := fun i hi => ha i (by omega)
    rw [activeProd, Z]
    split
    · rw [root_eq, right_distrib, one_mul, left_distrib, left_distrib, ih s a small]
      congr 1
      rw [mul_comm (total _ _), mul_total, mul_total, mul_total]
      apply total_congr
      intro q hq
      by_cases ok : q.all s = true
      · rw [if_pos ok]
        have step := erase_prod (root C L y) (root_square C L y ct sq)
          (C.distinct n q hq) (C.earlier n q hq) (List.all_eq_true.mp ok)
        calc
          _ = (a * weight L y n q) *
              (prod (root C L y) q * activeProd (root C L y) s n) := by grind
          _ = _ := by rw [step, ih _ _ (guard_erase L y sq small q), mul_assoc]
      · rw [if_neg ok, mul_zero]
        calc
          _ = (a * weight L y n q) *
              (prod (root C L y) q * activeProd (root C L y) s n) := by grind
          _ = 0 := by rw [weight_dead C L y small hq ok, zero_mul]
    · exact ih s a small

/-- The unguarded product counts only disjoint choices of root blocks. -/
theorem free_root_identity (ct : ∀ a : R, a + a = 0) (sq : ∀ i, L i * L i = 0)
    (n : Nat) :
    activeProd (root C L y) (fun _ => true) n = Z C L y n (fun _ => true) := by
  have h := invariant C L y ct sq n (fun _ => true) 1 (by intro i hi hf; contradiction)
  rwa [one_mul, one_mul] at h

end DualColoring.Circuit
