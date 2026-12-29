import ClockSpectra.FourDefs

/-! Integer powers of the invertible first-difference operator. -/
namespace ClockSpectra.Four

theorem diff_integral (p : Mask) : diff (integral p) = p := by
  funext n
  cases n <;> simp [diff,add,prepend,integral]

theorem integral_diff (p : Mask) : integral (diff p) = p := by
  funext n
  induction n with
  | zero => simp [integral,diff,add,prepend]
  | succ n ih =>
    rw [integral,ih]
    simp [diff,add,prepend]

theorem power_zero (p : Mask) : power 0 p = p := rfl

theorem power_succ (i : Int) (p : Mask) : power (i+1) p = diff (power i p) := by
  cases i with
  | ofNat i => rfl
  | negSucc i =>
    rw [power,integIter,diff_integral]
    cases i <;> rfl

theorem power_pred (i : Int) (p : Mask) : power (i-1) p = integral (power i p) := by
  have h := power_succ (i-1) p
  rw [show i-1+1=i by omega] at h
  rw [h,integral_diff]

theorem power_add (i j : Int) (p : Mask) : power (i+j) p = power i (power j p) := by
  cases i with
  | ofNat i =>
    induction i with
    | zero => simp [power_zero]
    | succ n ih =>
      rw [show Int.ofNat (n+1) = Int.ofNat n + 1 by rfl,
        show Int.ofNat n + 1 + j = Int.ofNat n + j + 1 by omega, power_succ,power_succ,ih]
  | negSucc i =>
    induction i with
    | zero =>
      rw [show Int.negSucc 0 + j = j - 1 by omega, power_pred]
      rfl
    | succ n ih =>
      rw [show Int.negSucc (n+1) = Int.negSucc n - 1 by omega,
        show Int.negSucc n - 1 + j = Int.negSucc n + j - 1 by omega,power_pred,power_pred,ih]

theorem diff_add (p q : Mask) : diff (add p q) = add (diff p) (diff q) := by
  funext n
  cases n with
  | zero => simp [diff,add,prepend]
  | succ n =>
    exact (by decide : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) =
      ((a ^^ c) ^^ (b ^^ d))) _ _ _ _

theorem integral_add (p q : Mask) :
    integral (add p q) = add (integral p) (integral q) := by
  have h := diff_add (integral p) (integral q)
  rw [diff_integral,diff_integral] at h
  rw [← h,integral_diff]

theorem power_distrib (i : Int) (p q : Mask) :
    power i (add p q) = add (power i p) (power i q) := by
  cases i with
  | ofNat i =>
    induction i with
    | zero => rfl
    | succ n ih => simp only [power,iterate] at *; rw [ih,diff_add]
  | negSucc i =>
    induction i with
    | zero => exact integral_add _ _
    | succ n ih =>
      rw [show Int.negSucc (n+1) = Int.negSucc n - 1 by omega,
        power_pred,power_pred,power_pred,ih,integral_add]

theorem power_nil (i : Int) : power i zero = zero := by
  have h := power_distrib i zero zero
  have a (p : Mask) : add p p = zero := by funext n; simp [add,zero]
  rw [a,a] at h
  exact h

theorem power_lights (i : Int) (xs : List Int) :
    power i (lights xs) = lights (xs.map (fun x => i+x)) := by
  induction xs with
  | nil => exact power_nil i
  | cons x xs ih => rw [lights,power_distrib,ih,← power_add,List.map_cons,lights]

theorem lights_toggle (i : Int) (xs : List Int) :
    lights (toggle i xs) = add (power i pulse) (lights xs) := by
  unfold toggle
  split
  · rename_i h
    induction xs with
    | nil => contradiction
    | cons x xs ih =>
      by_cases eq : x = i
      · subst x
        rw [List.erase_cons_head,lights]
        funext n; simp [add]
      · have hn : i ∈ xs := (List.mem_cons.mp h).resolve_left (Ne.symm eq)
        rw [List.erase_cons_tail (by simpa using eq),lights,ih hn,lights]
        funext n
        simp only [add]
        exact (by decide : ∀ a b c : Bool, (a ^^ (b ^^ c)) = (b ^^ (a ^^ c))) _ _ _
  · rfl

theorem toggle_nodup (i : Int) {xs : List Int} (h : xs.Nodup) : (toggle i xs).Nodup := by
  unfold toggle
  split
  · exact h.erase _
  · exact List.nodup_cons.mpr ⟨‹_›,h⟩

end ClockSpectra.Four
