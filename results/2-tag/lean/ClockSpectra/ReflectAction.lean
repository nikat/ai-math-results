import ClockSpectra.ReflectDefs

/-!
# The addition and reflection tokens

The equations are proved on the binary expansions of all integers, including
negative inputs. Induction on the requested bit justifies the recursive actions.
-/

namespace ClockSpectra.Reflect
open Letter

private theorem first (m : Nat) (w : List Letter) (n : Int) :
    action (table m) w (bits n) 0 = (decide (n % 2 = 1) ^^ parity w) := rfl

private theorem next_bit (m : Nat) (w : List Letter) (n : Int) (j : Nat) :
    action (table m) w (bits n) (j+1) =
      action (table m) (sweep (table m) (decide (n % 2 = 1)) w) (bits (n/2)) j := by
  have h : shift (bits n) = bits (n/2) := by funext i; rfl
  simp only [action, run_history, h, bits]

/-- EYE propagates the carry exactly on an odd input. -/
theorem y_action (m : Nat) (n : Int) :
    action (table m) (table m .Y) (bits n) = bits (n + 1) := by
  funext j
  induction j generalizing n with
  | zero =>
    rw [first, bits, show parity (table m Y) = true by simp [table]]
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  | succ j ih =>
    rw [next_bit,bits]
    by_cases h : n % 2 = 1
    · rw [decide_eq_true h, show (n+1)/2 = n/2 + 1 by omega]
      simpa [table,sweep] using ih (n/2)
    · rw [decide_eq_false h, show (n+1)/2 = n/2 by omega]
      simp [action,table,sweep]

private def shifts (m j : Nat) := (List.replicate j Y).flatMap (table m)

private theorem shift_action (m j : Nat) (n : Int) :
    action (table m) (shifts m j) (bits n) = bits (n + j) := by
  induction j generalizing n with
  | zero => funext i; simp [shifts,action]
  | succ j ih =>
    have hs : shifts m (j+1) = table m Y ++ shifts m j := by
      simp only [shifts,List.replicate_succ,List.flatMap_cons]
    rw [hs, action_append, y_action, ih]
    congr 1
    omega

/-- Both stripes of a paired prefix select exactly the same shifts. -/
private theorem paired (m j : Nat) (x : Bool) (u : List Letter) :
    sweep (table m) x (List.replicate (2*j) Y ++ u) =
      shifts m j ++ sweep (table m) x u := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hs : shifts m (j+1) = table m Y ++ shifts m j := by
      simp only [shifts,List.replicate_succ,List.flatMap_cons]
    rw [Nat.mul_succ, List.replicate_succ, List.replicate_succ, hs, List.append_assoc, ← ih]
    cases x <;> rfl

private theorem even_step (j : Nat) (x : Bool) :
    sweep (table (2*j)) x (table (2*j) X) =
      shifts (2*j) j ++ table (2*j) X := by
  have ht : table (2*j) X = List.replicate (2*j) Y ++ [X,X,E] := by
    simp [table, show 2*j % 2 = 0 by omega]
  conv => lhs; rw [ht, paired]
  cases x <;> simp [sweep, table]

private theorem odd_step (j : Nat) (x : Bool) :
    sweep (table (2*j+1)) x (table (2*j+1) X) =
      shifts (2*j+1) (j + x.toNat) ++ table (2*j+1) X := by
  have ht : table (2*j+1) X = E :: (List.replicate (2*j+1) Y ++ [X,X]) := by
    simp [table]
  conv => lhs; rw [ht,List.replicate_succ]
  cases x
  · change sweep (table (2*j+1)) false (List.replicate (2*j) Y ++ [X,X]) = _
    rw [paired]
    simp [sweep]
  · change table (2*j+1) Y ++
      sweep (table (2*j+1)) true (List.replicate (2*j) Y ++ [X,X]) = _
    rw [paired]
    simp [sweep, shifts, List.replicate_succ]

private theorem first_x (m : Nat) (n : Int) :
    action (table m) (table m X) (bits n) 0 = bits ((m : Int) - 1 - n) 0 := by
  have hp : parity (table m X) = decide (m % 2 = 0) := by
    apply Bool.eq_iff_iff.mpr
    have he : (table m X).length = m + 3 := by
      simp only [table]
      split <;> simp
    simp only [parity,he,decide_eq_true_eq]
    omega
  rw [first,hp,bits]
  by_cases hn : n % 2 = 1
  · rw [decide_eq_true hn]
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  · rw [decide_eq_false hn]
    apply Bool.eq_iff_iff.mpr
    simp
    omega

/-- The reflected suffix receives j shifts in the even family and j+x
shifts in the odd family. In both cases this gives the quotient by two of
the required output integer. -/
theorem x_action (m : Nat) (n : Int) :
    action (table m) (table m .X) (bits n) = bits ((m : Int) - 1 - n) := by
  funext i
  induction i generalizing n with
  | zero => exact first_x m n
  | succ i ih =>
    rw [next_bit,bits]
    obtain ⟨j,hj⟩ : ∃ j, m = 2*j ∨ m = 2*j+1 := ⟨m/2,by omega⟩
    rcases hj with rfl|rfl
    · rw [even_step, action_append, shift_action, ih]
      congr 1
      omega
    · rw [odd_step, action_append, shift_action, ih]
      by_cases hn : n % 2 = 1
      · rw [decide_eq_true hn]
        simp only [Bool.toNat_true]
        congr 1
        omega
      · rw [decide_eq_false hn]
        simp only [Bool.toNat_false]
        congr 1
        omega

end ClockSpectra.Reflect
