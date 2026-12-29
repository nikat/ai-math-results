import ClockSpectra.Powers

/-! Laurent support is unique. Shifting the exponents to the right reduces
independence to the last nonzero bit of a finite difference of a pulse. -/
namespace ClockSpectra.Four

theorem lights_perm {xs ys : List Int} (h : xs.Perm ys) : lights xs = lights ys := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [lights,ih]
  | swap x y xs =>
    funext n
    simp only [lights,add]
    exact (by decide : ∀ a b c : Bool, (a ^^ (b ^^ c)) = (b ^^ (a ^^ c))) _ _ _
  | trans _ _ ih ik => exact ih.trans ik

private theorem extremes (xs : List Int) (a : Int) :
    ∃ l h : Int, h ∈ a :: xs ∧ ∀ x ∈ a :: xs, l ≤ x ∧ x ≤ h := by
  induction xs generalizing a with
  | nil => exact ⟨a,a,by simp⟩
  | cons b xs ih =>
    obtain ⟨l,h,hh,hu⟩ := ih b
    refine ⟨min a l,max a h,?_,?_⟩
    · by_cases e : a ≤ h
      · rw [show max a h = h by omega]
        exact List.mem_cons_of_mem a hh
      · rw [show max a h = a by omega]
        simp
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|he
      · omega
      · specialize hu x he; omega

private theorem tail_zero (l h : Int) (xs : List Int)
    (hb : ∀ x ∈ xs, l ≤ x ∧ x < h) :
    power (-l) (lights xs) (h-l).toNat = false := by
  induction xs with
  | nil => rw [lights,power_nil]; rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hb
    rw [lights,power_distrib,← power_add]
    unfold add
    rw [ih hb.2, Bool.xor_false]
    have hx := hb.1
    rw [show -l + x = Int.ofNat (x-l).toNat by change -l+x = ↑(x-l).toNat; omega]
    exact (iterate_pulse_last _).2 _ (by omega)

theorem lights_nil {xs : List Int} (h : xs.Nodup) (he : lights xs = zero) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    obtain ⟨l,y,hy,hb⟩ := extremes xs a
    have hz := (hb y hy).1
    have hc := lights_perm (List.perm_cons_erase hy)
    have low : ∀ x ∈ (a :: xs).erase y, l ≤ x ∧ x < y := by
      intro x hx
      have hi := hb x (List.erase_subset hx)
      have hne : x ≠ y := by rintro rfl; exact h.not_mem_erase hx
      omega
    rw [he,lights] at hc
    have atY := congrArg (fun m => power (-l) m (y-l).toNat) hc
    simp only [power_nil, power_distrib, ← power_add, add, tail_zero l y _ low] at atY
    rw [show -l + y = Int.ofNat (y-l).toNat by change -l+y = ↑(y-l).toNat; omega] at atY
    simp [power,zero,(iterate_pulse_last _).1] at atY

private theorem lights_subset (xs ys : List Int) (hx : xs.Nodup) (hy : ys.Nodup)
    (he : lights xs = lights ys) : xs ⊆ ys := by
  induction ys generalizing xs with
  | nil =>
    rw [lights_nil hx he]
    exact List.Subset.refl _
  | cons y ys ih =>
    have e : lights (toggle y xs) = lights ys := by
      rw [lights_toggle,he,lights]
      funext n
      simp [add]
    have sub := ih (toggle y xs) (toggle_nodup y hx) (List.nodup_cons.mp hy).2 e
    intro x ha
    by_cases eq : x = y
    · simp [eq]
    · apply List.mem_cons_of_mem y
      apply sub
      unfold toggle
      split
      · exact (List.mem_erase_of_ne eq).mpr ha
      · exact List.mem_cons_of_mem y ha

theorem lights_unique {xs ys : List Int} (hx : xs.Nodup) (hy : ys.Nodup)
    (he : lights xs = lights ys) : xs.Perm ys :=
  (List.perm_ext_iff_of_nodup hx hy).mpr fun _ =>
    ⟨fun h => lights_subset xs ys hx hy he h, fun h => lights_subset ys xs hy hx he.symm h⟩

theorem power_free {j : Int} (h : power j pulse = pulse) : j = 0 := by
  cases j with
  | ofNat n =>
    have e := iterate_pulse n h
    subst n; rfl
  | negSucc n =>
    have h' := congrArg (power (Int.ofNat (n+1))) h
    rw [← power_add,show Int.ofNat (n+1) + Int.negSucc n = 0 by
      change ↑(n+1 : Nat) + Int.negSucc n = 0; omega, power_zero] at h'
    have e := iterate_pulse (n+1) h'.symm
    omega

end ClockSpectra.Four
