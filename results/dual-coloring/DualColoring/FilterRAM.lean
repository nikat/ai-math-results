import DualColoring.CellBits
import DualColoring.RAM

/-!
# Filtering a list by input bits in an arithmetic RAM

Scan the fixed list from right to left. Each time a selected item is
encountered, insert its value in column zero and shift the previous
columns by one. All other items leave the columns unchanged. A truncation
to m columns suffices for the first m outputs. The same recurrence gives
threshold and exact-length indicators with different initial columns.
-/

namespace DualColoring.RAM
open Lean.Grind Lean.Grind.Semiring

variable {Ω F : Type} [CommSemiring F] {A : Mem Ω F}

theorem Build.bitAnd {x y : Ω → Bool} (hx : A.Has (fun w => bit (x w)))
    (hy : A.Has (fun w => bit (y w))) :
    Build A 1 (fun B => B.Has (fun w => bit (x w && y w))) := by
  have h (a b : Bool) : bit (a && b) = (bit a : F) * bit b := by
    cases a <;> cases b <;> simp [bit, one_mul, zero_mul]
  simp only [h]
  exact Build.mul hx hy

variable (ct : ∀ z : F, z + z = 0)
include ct

theorem Build.mux {x : Ω → Bool} {u v : Ω → F} (hx : A.Has (fun w => bit (x w)))
    (hu : A.Has u) (hv : A.Has v) :
    Build A 3 (fun B => B.Has (fun w => if x w then u w else v w)) := by
  have h (b : Bool) (a d : F) : (if b then a else d) = bit b * (a + d) + d := by
    cases b
    · simp [bit, zero_mul, add_comm (0 : F), add_zero]
    · simp [bit, one_mul, add_assoc, ct, add_zero]
  simp only [h]
  refine (Build.add hu hv).bind (d := 2) fun _ e a => ?_
  refine (Build.mul (hx.mono e) a).bind (d := 1) fun _ e' b => ?_
  exact Build.add b ((hv.mono e).mono e')

def shift (init f : Nat → F) : List Nat → Nat → F
  | [], i => init i
  | a :: _, 0 => f a
  | _ :: l, i+1 => shift init f l i

variable {keep : Ω → Nat → Bool} {f : Ω → Nat → F}

theorem filterShift (V : List Nat) (m : Nat) (init : Nat → F)
    (flags : ∀ a ∈ V, A.Has (fun w => bit (keep w a)))
    (values : ∀ a ∈ V, A.Has (fun w => f w a)) :
    Build A (V.length * (m * 3))
      (fun B => ∀ i < m, B.Has (fun w => shift init (f w) (V.filter (keep w)) i)) := by
  induction V with
  | nil =>
    rw [List.length_nil, Nat.zero_mul]
    exact Build.pure (fun i _ => Has.lit A (init i))
  | cons a l ih =>
    rw [List.length_cons, Nat.succ_mul]
    refine (ih (fun i hi => flags i (List.mem_cons_of_mem _ hi))
      (fun i hi => values i (List.mem_cons_of_mem _ hi))).bind fun B e prev => ?_
    have b := Build.batch (List.range m) 3
      (fun i (C : Mem Ω F) => C.Has
        (fun w => shift init (f w) ((a :: l).filter (keep w)) i))
      (fun _ {_ _} ext h => h.mono ext) (fun i hi => by
        have lt := List.mem_range.mp hi
        have flag := (flags a List.mem_cons_self).mono e
        cases i with
        | zero =>
          have z (w : Ω) : shift init (f w) ((a :: l).filter (keep w)) 0 =
              if keep w a then f w a else shift init (f w) (l.filter (keep w)) 0 := by
            rw [List.filter_cons]; split <;> rfl
          simp only [z]
          exact Build.mux ct flag ((values a List.mem_cons_self).mono e) (prev _ lt)
        | succ i =>
          have s (w : Ω) : shift init (f w) ((a :: l).filter (keep w)) (i+1) =
              if keep w a then shift init (f w) (l.filter (keep w)) i
              else shift init (f w) (l.filter (keep w)) (i+1) := by
            rw [List.filter_cons]; split <;> rfl
          simp only [s]
          exact Build.mux ct flag (prev i (by omega)) (prev _ lt))
    simpa only [List.length_range, List.mem_range] using b

omit ct in
theorem shift_get (f : Nat → F) {V : List Nat} {i : Nat} (hi : i < V.length) :
    shift (fun _ => 0) f V i = f V[i]! := by
  rw [getElem!_pos V i hi]
  induction V generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (Nat.lt_of_succ_lt_succ hi)

omit ct in
private theorem shift_count (V : List Nat) (i : Nat) :
    shift (fun _ => (0 : F)) (fun _ => 1) V i = bit (decide (i < V.length)) := by
  induction V generalizing i with
  | nil => simp [shift, bit]
  | cons a l ih =>
    cases i with
    | zero => simp [shift, bit]
    | succ i => simpa [shift] using ih i

omit ct in
private theorem shift_exact (V : List Nat) (i : Nat) :
    shift (fun j => bit (decide (j = 0))) (fun _ => (0 : F)) V i =
      bit (decide (V.length = i)) := by
  induction V generalizing i with
  | nil => simp [shift, eq_comm]
  | cons a l ih =>
    cases i with
    | zero => simp [shift, bit]
    | succ i => simpa [shift] using ih i

theorem filterThreshold (V : List Nat) (r : Nat)
    (flags : ∀ a ∈ V, A.Has (fun w => bit (keep w a))) :
    Build A (V.length * ((V.length+1)*3))
      (fun B => B.Has (fun w => bit (decide (r ≤ (V.filter (keep w)).length)))) := by
  cases r with
  | zero =>
    simp only [Nat.zero_le, decide_true]
    exact (Build.pure (P := fun B => B.Has (fun _ => bit true)) (Has.lit A _)).weaken
      (Nat.zero_le _)
  | succ i =>
    by_cases h : i < V.length + 1
    · refine (filterShift ct (f := fun _ _ => 1) V (V.length+1) (fun _ => 0) flags
        (fun _ _ => Has.lit A 1)).map fun _ _ out => ?_
      simpa only [shift_count, Nat.lt_iff_add_one_le] using out i h
    · have no (w : Ω) : ¬ i+1 ≤ (V.filter (keep w)).length := by
        have := List.length_filter_le (keep w) V
        omega
      simp only [no, decide_false]
      exact (Build.pure (P := fun B => B.Has (fun _ => bit false)) (Has.lit A _)).weaken
        (Nat.zero_le _)

theorem filterLengths (V : List Nat)
    (flags : ∀ a ∈ V, A.Has (fun w => bit (keep w a))) :
    Build A (V.length * ((V.length+1)*3))
      (fun B => ∀ N ≤ V.length, B.Has (fun w => bit (decide ((V.filter (keep w)).length = N)))) := by
  refine (filterShift ct (f := fun _ _ => 0) V (V.length+1)
    (fun j => bit (decide (j = 0))) flags (fun _ _ => Has.lit A 0)).map fun _ _ out N h => ?_
  simpa only [shift_exact] using out N (Nat.lt_succ_of_le h)

theorem filterLength (V : List Nat) (N : Nat)
    (flags : ∀ a ∈ V, A.Has (fun w => bit (keep w a))) :
    Build A (V.length * ((V.length+1)*3))
      (fun B => B.Has (fun w => bit (decide ((V.filter (keep w)).length = N)))) := by
  by_cases h : N < V.length + 1
  · exact (filterLengths ct V flags).map fun _ _ out => out N (Nat.le_of_lt_succ h)
  · have no (w : Ω) : (V.filter (keep w)).length ≠ N := by
      have := List.length_filter_le (keep w) V
      omega
    simp only [no, decide_false]
    exact (Build.pure (P := fun B => B.Has (fun _ => bit false)) (Has.lit A _)).weaken
      (Nat.zero_le _)

end DualColoring.RAM
