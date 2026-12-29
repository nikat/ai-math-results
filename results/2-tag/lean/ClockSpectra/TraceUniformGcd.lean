import ClockSpectra.TraceUniformLower
namespace ClockSpectra.Trace.Four
variable {P : Rules}

theorem Uniform.blocks (h : Uniform P) (hv : extraB P%2=1)
    (k a b : Nat) (ha : 2*A P*k = 3*a) (hb : B P*k = 3*b) :
    TokenLength P zero a ∧ TokenLength P zero b := by
  let w : Word := List.replicate k 1
  have hx : w.count 0 = 0 := by simp [w,List.count_replicate]
  have hy : w.count 1 = k := by simp [w]
  have hl : w.length = k := by simp [w]
  have ht := (expansions h.toPattern w).2.2
  rw [hx,hy,hl,Nat.mul_zero] at ht
  have hs := stripe_lengths (w.flatMap P)
  have hz := Binary.count_stripe 1 (w.flatMap P)
  rw [(expansions h.toPattern w).2.1,hx] at hz
  have he := h.toPattern.right_extra
  have hf := Nat.mul_le_mul_right k (show 3 ≤ extraB P by omega)
  constructor
  · apply h.pad (h.bal w true)
    · unfold A at ha
      rw [Nat.mul_assoc,Nat.add_mul] at ha
      unfold subword
      omega
    · have hc : (subword P w true).count 1 = 0 := by unfold subword; omega
      unfold score
      rw [h.upper,hc,hy,Nat.mul_zero,Nat.add_zero,← Nat.mul_assoc,Nat.mul_comm (A P)]
      exact ha
  · have hw : Balanced P w := by intro x; unfold subword; cases x <;> omega
    apply h.pad hw
    · unfold B at hb
      rw [Nat.add_mul] at hb
      omega
    · unfold score
      rw [hx,hy,Nat.mul_zero,Nat.zero_add]
      exact hb

def divisor (P : Rules) := Nat.gcd (2*A P) (B P)
def uniformClass (P : Rules) : Label := if divisor P ∣ 3 then .II else .I

theorem Uniform.correct (h : Uniform P) (hv : extraB P%2=1) : HasClass P (uniformClass P) := by
  have ha : divisor P ∣ 2*A P := Nat.gcd_dvd_left _ _
  have hb : divisor P ∣ B P := Nat.gcd_dvd_right _ _
  unfold uniformClass
  split
  next he =>
    apply Singleton.yes_class
    · apply (nonzero_iff_gcd_one P).mpr
      refine ⟨fun n _ => Nat.one_dvd _,?_⟩
      intro d hd
      obtain ⟨k,hk⟩ := he
      obtain ⟨a,ha⟩ := ha
      obtain ⟨b,hb⟩ := hb
      obtain ⟨hu,hv⟩ := h.blocks hv k a b (by rw [ha,hk]; grind) (by rw [hb,hk]; grind)
      have h₁ : divisor P*d ∣ divisor P :=
        Nat.dvd_gcd (by rw [ha]; exact Nat.mul_dvd_mul_left _ (hd a hu))
          (by rw [hb]; exact Nat.mul_dvd_mul_left _ (hd b hv))
      have hp : 0 < divisor P := by
        by_cases hg : divisor P = 0
        · rw [hg] at hk; simp at hk
        · omega
      exact Nat.dvd_of_mul_dvd_mul_left hp (by rw [Nat.mul_one]; exact h₁)
    · rintro m n ⟨w,_,hw⟩
      exact (h.token hw).1
  next he =>
    apply no_consecutive
    have aux {k l m} (hw : identities P k l m) : divisor P ∣ 6*m := by
      obtain ⟨w,_,_,rfl,hw⟩ := hw
      have ht := (h.token hw).2
      rw [show 6*w.length = 2*score P w by omega]
      unfold score
      rw [Nat.mul_add,← Nat.mul_assoc]
      exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd ha _)
        (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd hb _) _)
    intro k l i j n hn hm
    have ht := aux hm
    rw [Nat.mul_succ] at ht
    have hz := (Nat.dvd_add_iff_right (aux hn)).mpr ht
    have ho : B P%2=1 := by unfold B; omega
    have hp := Nat.le_of_dvd (by decide : 0 < 6) hz
    have hodd : divisor P%2=1 := by
      by_cases hs : 2 ∣ divisor P
      · have := Nat.dvd_trans hs hb; omega
      omega
    apply he
    rcases (show divisor P = 1 ∨ divisor P = 3 ∨ divisor P = 5 by omega) with e|e|e
    · rw [e]; decide
    · rw [e]; decide
    · rw [e] at hz; omega
end ClockSpectra.Trace.Four
