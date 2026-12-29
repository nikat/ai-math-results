import ClockSpectra.Powers

/-!
# Actions of the four production tokens

The first argument of `cell` selects integration (true) or differentiation
(false). The second is the current flip. All statements quantify over every
input history or stream.
-/

namespace ClockSpectra.Four
open Letter

def cell : Bool → Bool → List Letter
  | true, false => [e,z,I,I]
  | true, true => [e,e,z,I,I]
  | false, false => [D,D,e,z]
  | false, true => [D,D,e,z,e]

theorem cell_parity (k s : Bool) : parity (cell k s) = s := by
  cases k <;> cases s <;> rfl

theorem cell_step (k s x : Bool) :
    sweep table x (cell k s) = cell k (x ^^ (k && s)) := by
  cases k <;> cases s <;> cases x <;> rfl

theorem cell_run (k s : Bool) (xs : List Bool) :
    ∃ t, run table (cell k s) xs = cell k t := by
  induction xs generalizing s with
  | nil => exact ⟨s,rfl⟩
  | cons x xs ih => rw [run, cell_step]; exact ih _

theorem token_bound (i : Letter) (xs : List Bool) : (run table (table i) xs).length ≤ 5 := by
  have bound (k : Bool) : (run table (cell k false) xs).length ≤ 5 := by
    obtain ⟨t,ht⟩ := cell_run k false xs
    rw [ht]
    cases k <;> cases t <;> decide
  cases i with
  | I => exact bound true
  | D => exact bound false
  | z =>
    cases xs with
    | nil => decide
    | cons x xs => cases x <;> simp [table,run,sweep]
  | e => simp [table]

theorem tokens_bound (w : List Letter) (xs : List Bool) :
    (run table (w.flatMap table) xs).length ≤ 5 * w.length := by
  induction w generalizing xs with
  | nil => simp
  | cons i w ih =>
    rw [List.flatMap_cons, run_append, List.length_append, List.length_cons, Nat.mul_succ,
      Nat.add_comm _ 5]
    exact Nat.add_le_add (token_bound i xs) (ih _)

theorem tokens_bounded (w : List Letter) : Bounded table (w.flatMap table) :=
  ⟨5 * w.length, tokens_bound w⟩

/-- The bound on the first two sections extends to arbitrary physical words. -/
theorem physical_bounded (w : List Letter) : Bounded table w := by
  apply bounded_letters.mpr
  intro i _
  refine ⟨5,?_⟩
  rintro (_ | ⟨x,xs⟩)
  · exact Nat.le_of_lt (by decide : 1 < 5)
  · cases x
    · simpa only [run,sweep,Bool.false_eq_true,ite_false,List.append_nil] using token_bound i xs
    · simp [run,sweep]

theorem cell_first (k s : Bool) (p : Mask) :
    action table (cell k s) p 0 = (p 0 ^^ s) := by
  change (p 0 ^^ parity (cell k s)) = _
  rw [cell_parity]

theorem cell_tail (k s : Bool) (p : Mask) (n : Nat) :
    action table (cell k s) p (n+1) =
      action table (cell k (p 0 ^^ (k && s))) (shift p) n := by
  simp only [action, run_history, cell_step, shift]

/-- The next flip is the previous output for I and the previous input for D. -/
theorem cell_next (k s : Bool) (p : Mask) (n : Nat) :
    action table (cell k s) p (n+1) =
      (p (n+1) ^^ (if k then action table (cell k s) p n else p n)) := by
  induction n generalizing s p with
  | zero =>
    rw [cell_tail, cell_first, cell_first]
    cases k <;> simp [shift]
  | succ n ih =>
    rw [cell_tail k s p (n+1), cell_tail k s p n]
    exact ih (p 0 ^^ (k && s)) (shift p)

theorem integral_action (p : Mask) : action table (table I) p = integral p := by
  change action table (cell true false) p = integral p
  funext n
  induction n with
  | zero => rw [cell_first, integral, Bool.xor_false]
  | succ n ih => rw [cell_next, ite_eq_left rfl, ih, integral]

theorem diff_action (p : Mask) : action table (table D) p = diff p := by
  change action table (cell false false) p = diff p
  funext n
  cases n with
  | zero => exact cell_first false false p
  | succ n => exact cell_next false false p n

theorem pulse_action (p : Mask) : action table (table z) p = add p pulse := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    unfold action
    rw [run_history]
    cases h : p 0 <;> simp [sweep,table,add,pulse,prepend,zero]

theorem erase_action (p : Mask) : action table (table e) p = p := by
  funext n
  simp [action,table]

/-- Read the walk from the right end of the index word. A pulse inserted on
the left is transported by the remaining product to the current site. -/
theorem tokens_action (w : List Letter) (p : Mask) :
    action table (w.flatMap table) p = add (power (pos w) p) (lights (sites w)) := by
  induction w generalizing p with
  | nil =>
    change action table (table e) p = add p zero
    rw [erase_action]
    funext n
    simp [add,zero]
  | cons i w ih =>
    rw [List.flatMap_cons, action_append, ih]
    cases i with
    | I =>
      rw [integral_action,pos,Int.sub_eq_add_neg,power_add]
      rfl
    | D =>
      rw [diff_action,pos,power_add]
      rfl
    | z =>
      rw [pulse_action,pos,sites,lights_toggle,power_distrib]
      funext n
      exact Bool.xor_assoc _ _ _
    | e => rw [erase_action,pos]; rfl

end ClockSpectra.Four
