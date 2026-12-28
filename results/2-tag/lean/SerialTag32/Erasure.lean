import SerialTag32.Cells

/-! A report is visible for exactly one raw time step. Its payload can
be recovered from the word alone. Erasure takes exactly the frame length. -/
namespace SerialTag32
open Letter

@[simp] theorem unmark_length (xs : List Item) :
    (unmark xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [unmark, ih]

def readPairs : Word → Option (List Cell)
  | [] => some []
  | sP i :: xP j :: w =>
      if i == j then (readPairs w).map (.clock i :: ·) else none
  | sA i :: xA j :: w | sA i :: xB j :: w =>
      if i == j then (readPairs w).map (.data i :: ·) else none
  | _ => none

def observe : Word → Option (List Cell)
  | L :: X :: w => readPairs w
  | _ => none

theorem readPairs_pairs (xs : List Item) :
    readPairs (pairs xs) = some (unmark xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [pairs, readPairs, ih, unmark]

theorem read_frame (xs : List Item) : observe (frame xs) = some (unmark xs) :=
  readPairs_pairs xs

theorem no_marker {u : Word} (h : marker u = false) : observe u = none := by
  match u with
  | [] => rfl
  | [x] => cases x <;> rfl
  | x :: y :: _ =>
    cases x <;> first | rfl | (cases y <;> first | rfl | contradiction)

/-- Once E is aligned with each head, no new letters are appended. -/
theorem delete_seed (cs : List Cell) :
    Quiet cs.length (E :: seed cs) [E] := by
  induction cs with
  | nil => exact Quiet.zero _
  | cons c cs ih =>
    cases c <;> refine Quiet.cons rfl ?_ <;> simpa [prod] using ih

theorem frame_length (xs : List Item) :
    (frame xs).length = 2 * xs.length + 2 := by
  simp [frame, Nat.add_assoc]

theorem erasure (xs : List Item) :
    Quiet ((frame xs).length - 1) (advance (frame xs)) [E] := by
  have h := sweep (pairs xs) [E,T,E] (pairs_clean xs) (by decide)
  rw [pairs_even, pairs_scan, pairs_length] at h
  have j : Quiet ((unmark xs).length + 1) (E :: T :: E :: seed (unmark xs)) [E] :=
    Quiet.cons rfl (by simpa [prod] using delete_seed (unmark xs))
  have e : (frame xs).length - 1 =
      (2 * xs.length + 1) / 2 + ((unmark xs).length + 1) := by
    rw [frame_length, unmark_length]; omega
  rw [e]
  exact h.trans j

theorem forever_E (n : Nat) : run n [E] = [E] := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

/-- The observer at time t is the only report over the entire padded run.
At times strictly below stopAt the machine has a deletion available. -/
structure Finished (u : Word) (data : List Cell) (t stopAt : Nat) : Prop where
  later : t < stopAt
  answer : observe (run t u) = some data
  unique : ∀ i, marker (run i u) = true ↔ i = t
  live : ∀ i < stopAt, step (run i u) ≠ none
  stop : run stopAt u = [E]

def Diverges (u : Word) : Prop :=
  ∀ i, step (run i u) ≠ none ∧ marker (run i u) = false

/-- This theorem controls all intermediate times, including those between
two macro boundaries and the infinite stationary suffix after termination. -/
theorem finish_at {t : Nat} {u : Word} {xs : List Item}
    (h : Quiet t u (frame xs)) :
    Finished u (unmark xs) t (t + (frame xs).length) := by
  have len := frame_length xs
  have tail : Quiet ((frame xs).length - 1) (run (t+1) u) [E] := by
    rw [run_add, h.finish]
    exact erasure xs
  have stopped : run (t + (frame xs).length) u = [E] := by
    rw [show t + (frame xs).length = t+1 + ((frame xs).length-1) by omega, run_add]
    exact tail.finish
  have middle (i : Nat) (hi : t < i) (hj : i < t + (frame xs).length) :
      step (run i u) ≠ none ∧ marker (run i u) = false := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show t+1 ≤ i by omega)
    rw [run_add]
    exact tail.before k (by omega)
  refine ⟨by omega, by rw [h.finish, read_frame], ?_, ?_, stopped⟩
  · intro i
    by_cases e : i = t
    · subst i; rw [h.finish]; simp [frame, marker]
    suffices marker (run i u) = false by simp [this, e]
    by_cases a : i < t
    · exact (h.before i a).2
    by_cases b : i < t + (frame xs).length
    · exact (middle i (by omega) b).2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt b)
    rw [run_add, stopped, forever_E]
    rfl
  · intro i hi
    by_cases a : i < t
    · exact (h.before i a).1
    by_cases e : i = t
    · rw [e, h.finish]; simp [frame, step]
    exact (middle i (by omega) hi).1

end SerialTag32
