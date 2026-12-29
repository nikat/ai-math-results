import ClockSpectra.TraceFourCounts

/-! If the four copies are equally divided, an odd identity in the
odd-copying-gap case would make v+4u divisible by every power of two. -/
namespace ClockSpectra.Trace.Four
variable {H : Family} {u v k l m : Nat}

theorem equal_case (h : Steps H u v equal) (hv : v%2 = 0) (hp : 0 < v)
    (hw : H k l m) : m%2 = 0 := by
  have hm := parity h hw
  rw [hv] at hm
  by_cases hk : k%2 = 0
  · rcases (show u%2=0 ∨ u%2=1 by omega) with he|he <;> rw [he] at hm <;> omega
  let D := v+4*u
  have all (n : Nat) : 2^n ∣ D ∧ ∀ i j r, H i j r → 2^n ∣ r+u*i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.pow_succ,Nat.mul_comm]
      let d := 2^n
      have hd := ih.1
      have hu := ih.2
      have next {i j r} (hh : H i j r) : 2*d ∣ (r+u*i)+D*j := by
        obtain ⟨x,y,z,w,t,hx,_,_,_,he,hs,_⟩ := h _ _ _ hh
        unfold equal at hs
        have ht := Nat.mul_dvd_mul_left 2 (hu _ _ _ hx)
        rw [hs] at ht
        rw [show r+u*i+D*j = 2*(t+u*(2*j)) by unfold D; grind]
        exact ht
      obtain ⟨x,y,z,w,t,hx,hz,_,hb,_,hs,hs'⟩ := h _ _ _ hw
      unfold equal at hs hs'
      have eq : x = z := hs.trans hs'.symm
      rw [← eq] at hz
      have ha := Nat.dvd_add (next hx) (next hz)
      have ht := Nat.mul_dvd_mul_left 2 (hu _ _ _ hx)
      rw [show t+u*x+D*y+(t+u*x+D*w) = 2*(t+u*x)+D*k by grind] at ha
      have hdk := (Nat.dvd_add_iff_right ht).mpr ha
      have hd' : 2*d ∣ D := by
        have h₁ := Nat.dvd_mul_right_of_dvd (Nat.mul_dvd_mul_left 2 hd) (k/2)
        have he : D*k = 2*D*(k/2)+D := by
          have hk' : k = 2*(k/2)+1 := by omega
          calc
            D*k = D*(2*(k/2)+1) := congrArg (fun f => D*f) hk'
            _ = _ := by grind only
        rw [he] at hdk
        exact (Nat.dvd_add_iff_right h₁).mpr hdk
      exact ⟨hd',fun _ _ _ hh =>
        (Nat.dvd_add_iff_left (Nat.dvd_mul_right_of_dvd hd' _)).mpr (next hh)⟩
  have := Nat.le_of_dvd (show 0 < D by unfold D; omega) (all D).1
  exact False.elim (Nat.not_lt_of_ge this Nat.lt_two_pow_self)

end ClockSpectra.Trace.Four
