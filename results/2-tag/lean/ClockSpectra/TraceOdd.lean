import ClockSpectra.TraceWords

/-!
# Mixed critical pairs above a copier have zero spectrum

This proof avoids finite prefix groups and gap enumeration. The lattice
argument reduces to two iterations of the section equations. In the
same-stripe case the necessary conditions close modulo four.
-/
namespace ClockSpectra.Trace
variable {P : Rules} {m : Mask}

theorem no_consecutive
    (h : ∀ k l i j n, identities P k l n → identities P i j (n+1) → False) :
    HasClass P .I := by
  intro m
  constructor
  · intro hm
    have hz : m = zero := by
      apply Classical.byContradiction
      intro hn
      obtain ⟨k,⟨w,hw,h₁⟩,⟨v,hv,h₂⟩⟩ := (pulse_iff_consecutive P).mp (spectrum_pulse hm hn)
      exact h _ _ _ _ k ⟨w,rfl,rfl,hw,h₁⟩ ⟨v,rfl,rfl,hv,h₂⟩
    exact fun n => congrFun hz n
  · intro hm
    rw [show m = zero from funext hm]
    exact spectrum_zero P

private theorem incompatible {j d n : Nat}
    (hj : 0 < j) (hd : j < d) (ha : d ∣ j*n) (hb : d ∣ j*(n+1)) : False := by
  rw [Nat.mul_succ] at hb
  exact Nat.not_lt_of_ge (Nat.le_of_dvd hj ((Nat.dvd_add_iff_right ha).mpr hb)) hd

theorem first (h : Pattern P 1 2) (hp : 0 < (P 0).count 2 + (P 1).count 2) :
    HasClass P .I := by
  have ht : 3 < 2*extraA P + extraB P := by
    rw [h.left_extra,h.right_extra]
    omega
  apply no_consecutive
  intro k l i j n hk hi
  rcases first_laws h with hs|hs|⟨σ,hs⟩
  · have step := identity_steps h hs (by unfold Additive splitA; constructor <;> intros <;> omega)
    exact incompatible (by decide) ht (first_split step hk) (first_split step hi)
  · have step := identity_steps h hs (by unfold Additive joinedA; constructor <;> intros <;> omega)
    have ha := first_joined step hk
    have hb := first_joined step hi
    have := Nat.le_of_dvd (by decide : 0 < 1) ((Nat.dvd_add_iff_right ha).mpr hb)
    omega
  · have step := identity_steps h hs (by
      cases σ <;> simp only [Additive,pairedA,Bool.false_eq_true,ite_false,ite_true] <;>
        constructor <;> intros <;> first | trivial | omega)
    have := first_same step hk
    have := first_same step hi
    omega

theorem second (h : Pattern P 2 1) : HasClass P .I := by
  have ht : 1 < extraA P + extraB P := by
    rw [h.left_extra,h.right_extra]
    omega
  apply no_consecutive
  intro k l i j n hk hi
  rcases second_laws h with hs|hs
  · have step := identity_steps h hs (by unfold Additive splitB; constructor <;> intros <;> omega)
    have ha := second_split step hk
    have hb := second_split step hi
    have := Nat.le_of_dvd (by decide : 0 < 1) ((Nat.dvd_add_iff_right ha).mpr hb)
    omega
  · have step := identity_steps h hs (by unfold Additive pairedB; constructor <;> intros <;> omega)
    have := second_same step hk
    have := second_same step hi
    omega

/-- Arbitrary numbers and placements of the copying letter in either rule. -/
theorem trace_odd (P : Rules) (hc : P 2 = [2]) (ha : (P 0).count 0 = 1)
    (hb : (P 1).count 1 = 0) (hp : 0 < (P 0).count 2 + (P 1).count 2)
    (hm : ((P 0).count 1 = 1 ∧ (P 1).count 0 = 2) ∨
          ((P 0).count 1 = 2 ∧ (P 1).count 0 = 1)) :
    HasClass P .I := by
  rcases hm with ⟨hx,hy⟩|⟨hx,hy⟩
  · exact first ⟨hc,ha,hx,hy,hb,by decide⟩ hp
  · exact second ⟨hc,ha,hx,hy,hb,by decide⟩

end ClockSpectra.Trace
