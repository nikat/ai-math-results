import ClockSpectra.ExtraResonance

/-! Upstream parents with one copy of themselves are always obstructed.
For a parent with no self-copy a common divisor is also an obstruction. -/
namespace ClockSpectra.Extra
open Profile ClockSpectra.Singleton Same

variable {P : Rules} {q r d : Nat} {w : W}

theorem mass_div (hq : d ∣ q) : (d : Int) ∣ mass q w ↔ d ∣ w.length := by
  have he : (d : Int) ∣ ((w.count 0 * q : Nat) : Int) :=
    Int.ofNat_dvd.mpr (Nat.dvd_mul_left_of_dvd hq _)
  unfold mass
  constructor
  · intro hd
    apply Int.ofNat_dvd.mp
    simpa using Int.dvd_add hd he
  · exact fun hd => Int.dvd_sub (Int.ofNat_dvd.mpr hd) he

theorem obstruction (hd : 1 < d) (h : ∀ u : W, Realizes P (u.flatMap P) zero → d ∣ u.length) :
    HasClass P .I := by
  apply no_class
  intro hn
  have he := ((nonzero_iff_gcd_one P).mp hn).2 d (by rintro _ ⟨u,rfl,hu⟩; exact h _ hu)
  have := Nat.le_of_dvd (by decide : 0 < 1) he
  omega

theorem Source.subsystem (h : Source P 0 1 q) (ht : Realizes P w zero)
    (hw : w.count 1 = 0) : q ∣ w.length :=
  (mass_div (Nat.dvd_refl _)).mp (by rw [h.lower hw ht];simp)

theorem Source.divisible (h : Source P 0 1 q) (hb : (P 1).count 1 = 1)
    (hd : drift P q = 0) (ht : Realizes P w zero) : q ∣ w.length := by
  generalize he : w.count 1 = k
  induction k using Nat.strongRecOn generalizing w with
  | ind k ih =>
    by_cases hz : k = 0
    · exact h.subsystem ht (he.trans hz)
    obtain ⟨x,hx⟩ : ∃ x, (stripe x w).count 1 < k := by
      have ha := Binary.count_stripe 1 w
      by_cases hl : (stripe false w).count 1 < k
      · exact ⟨false,hl⟩
      · exact ⟨true,by omega⟩
    have hu := realizes_step ht x
    rw [sweep_stripe] at hu
    obtain ⟨hm,hc⟩ := h.flat (stripe x w)
    rw [hd,Int.mul_zero,Int.add_zero] at hm
    rw [hb,Nat.mul_one] at hc
    have hh := (mass_div (Nat.dvd_refl q)).mpr (ih _ hx hu hc)
    rw [hm] at hh
    have heq : w.length = 2*(stripe x w).length := by
      have he' : parity w = false := ht.2 []
      have := stripe_lengths w
      simp [parity] at he'
      cases x <;> omega
    rw [heq]
    exact Nat.dvd_mul_left_of_dvd ((mass_div (Nat.dvd_refl q)).mp hh) _

theorem Source.parent (h : Source P 0 1 q) (hb : (P 1).count 1 = 1) : HasClass P .I := by
  apply obstruction h.large
  intro u ht
  obtain ⟨hm,hc⟩ := h.flat u
  rw [hb,Nat.mul_one] at hc
  apply (mass_div (Nat.dvd_refl q)).mp
  by_cases hz : u.count 1 = 0
  · rw [h.lower (hc.trans hz) ht,hz] at hm
    simp at hm
    exact hm.symm ▸ Int.dvd_zero _
  · have he := h.resonance hb ht (by omega)
    rw [he,Int.mul_zero,Int.add_zero] at hm
    rw [← hm]
    exact (mass_div (Nat.dvd_refl q)).mpr (h.divisible hb he ht)

theorem Source.direct (h : Source P 0 1 q) (hb : (P 1).count 1 = 0)
    (hbad : Nat.gcd q (drift P q).natAbs ≠ 1) : HasClass P .I := by
  let d := Nat.gcd q (drift P q).natAbs
  have hq : d ∣ q := Nat.gcd_dvd_left _ _
  have hd : (d:Int) ∣ drift P q := Int.natAbs_dvd_natAbs.mp (Nat.gcd_dvd_right _ _)
  have hl := Nat.pos_of_dvd_of_pos hq (Nat.lt_trans (by decide : 0 < 1) h.large)
  apply obstruction (show 1 < d by omega)
  intro u ht
  obtain ⟨hm,hc⟩ := h.flat u
  rw [hb,Nat.mul_zero] at hc
  rw [h.lower hc ht] at hm
  apply (mass_div hq).mp
  have hx : (d:Int) ∣ (u.count 1 : Int) * drift P q := Int.dvd_mul_of_dvd_right hd
  rw [show mass q u = -(u.count 1 * drift P q) by omega]
  exact Int.dvd_neg.mpr hx

theorem independent (ha : Source P 0 1 q) (hb : Source P 1 0 r)
    (hbad : Nat.gcd q r ≠ 1) : HasClass P .I := by
  let d := Nat.gcd q r
  have hq : d ∣ q := Nat.gcd_dvd_left _ _
  have hr : d ∣ r := Nat.gcd_dvd_right _ _
  have hl := Nat.pos_of_dvd_of_pos hq (Nat.lt_trans (by decide : 0 < 1) ha.large)
  have aux (w : W) (hw : Realizes P w zero) : d ∣ w.length := by
    let m := fun v : W => mass q v - ((v.count 1*r : Nat):Int)
    have hg : Grade (op P true w) (m w) := by
      apply grade_word _ (by simp [m,mass]) _
      · intro a h
        have hh := bounded_letters.mp hw.1 a h
        rcases ha.cover a with rfl|rfl|rfl
        · exact (ha.gradeA hh).reindex (by simp [m,mass])
        · exact (hb.gradeA hh).reindex (by simp [m,mass])
        · exact (ha.gradeC).reindex (by simp [m,mass])
      · intro a v
        simp [m,mass,List.count_cons,Int.add_mul]
        omega
    have he := (hg.translation (token_op hw)).1
    apply (mass_div hq).mp
    rw [show mass q w = ((w.count 1*r : Nat):Int) by unfold m at he; omega]
    exact Int.ofNat_dvd.mpr (Nat.dvd_mul_left_of_dvd hr _)
  apply obstruction (show 1 < d by omega)
  intro u ht
  have hg := (mass_div hq).mpr (aux _ ht)
  rw [(ha.flat u).1] at hg
  have hd : (d:Int) ∣ drift P q := by
    have hc := List.count_eq_zero.mpr hb.closed
    simp [drift,mass,hc,hb.len]
    exact Int.ofNat_dvd.mpr hr
  have hx : (d:Int) ∣ (u.count 1 : Int) * drift P q := Int.dvd_mul_of_dvd_right hd
  have he := Int.dvd_sub hg hx
  exact (mass_div hq).mp (by simpa using he)

end ClockSpectra.Extra

