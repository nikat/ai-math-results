import ClockSpectra.TraceUniform

namespace ClockSpectra.Trace.Four
variable {P : Rules} {w : Word} {m : Mask}

theorem next (hw : Realizes P (w.flatMap P) m) (x : Bool) :
    Realizes P ((subword P w x).flatMap P) (shift m) := by
  unfold subword
  rw [← sweep_stripe]
  exact realizes_step hw x

theorem Uniform.even (h : Uniform P) (hb : Balanced P w)
    (hw : Realizes P (w.flatMap P) m) : m 0 = false := by
  let a := subword P w false
  let b := subword P w true
  have he : (a.flatMap P).length % 2 = (b.flatMap P).length % 2 := by
    have ht : ClockSpectra.parity (a.flatMap P) = ClockSpectra.parity (b.flatMap P) :=
      ((next hw false).2 []).trans ((next hw true).2 []).symm
    simp [ClockSpectra.parity,-List.length_flatMap] at ht
    omega
  rw [(expansions h.toPattern a).2.2,(expansions h.toPattern b).2.2] at he
  have hf : a.count 0 = b.count 0 := (h.upper w false).trans (h.upper w true).symm
  have hg : a.count 1 = b.count 1 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    ((hb false).trans (hb true).symm)
  rw [hf,hg] at he
  have ht : ClockSpectra.parity (w.flatMap P) = m 0 := hw.2 []
  have hs := stripe_lengths (w.flatMap P)
  simp [ClockSpectra.parity,-List.length_flatMap] at ht
  unfold a b subword at he
  cases hz : m 0 <;> simp [hz,-List.length_flatMap] at * <;> omega

theorem Uniform.flat (h : Uniform P) (hb : Balanced P w)
    (hw : Realizes P (w.flatMap P) m) : m = zero := by
  funext n
  induction n generalizing w m with
  | zero => exact h.even hb hw
  | succ n ih => exact ih (h.bal w false) (next hw false)

theorem Uniform.token (h : Uniform P) (hw : Realizes P (w.flatMap P) m) :
    m = zero ∧ score P w = 3*w.length := by
  have hz := h.flat (h.bal w false) (next hw false)
  have hs (x) := h.value (h.bal w x) (show Good P (subword P w x) from by have ht := next hw x; rw [hz] at ht; exact ht)
  have ha := hs false
  have hb := hs true
  unfold score at ha hb
  rw [h.upper] at ha hb
  have hh := stripe_lengths (w.flatMap P)
  unfold subword at ha hb
  have he : (stripe false (w.flatMap P)).count 1 = (stripe true (w.flatMap P)).count 1 := by
    have hp : 3 < B P := by unfold B; have := h.positive; omega
    rcases Nat.lt_trichotomy ((stripe false (w.flatMap P)).count 1)
      ((stripe true (w.flatMap P)).count 1) with hl|hl|hl
    · have := Nat.mul_le_mul_left (B P) hl
      rw [Nat.mul_succ] at this
      omega
    · exact hl
    · have := Nat.mul_le_mul_left (B P) hl
      rw [Nat.mul_succ] at this
      omega
  have ht := (Binary.count_stripe 1 (w.flatMap P)).trans (expansions h.toPattern w).2.1
  have hbal : Balanced P w := by intro x; unfold subword; cases x <;> omega
  have hm := h.flat hbal hw
  exact ⟨hm,h.value hbal (by rw [hm] at hw; exact hw)⟩

end ClockSpectra.Trace.Four
