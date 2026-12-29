import ClockSpectra.NoneraseChecks

/-! A common reduction for the three odd closed pairs. -/
namespace ClockSpectra.OddPair
open Profile
abbrev W := List Letter
variable {P : Rules} {w : W}

structure Core (P : Rules) : Prop where
  closed : ∀ i, 0 ∉ P i
  even : parity (P 0) = false
  odd : ∀ i, (0 : Letter) ≠ i → parity (P i) = true

theorem Core.noC (h : Core P) (w : W) : 0 ∉ w.flatMap P := by
  intro hv
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hv
  exact h.closed _ hi

theorem Core.eq (h : Core P) (hw : 0 ∉ w) : parity (w.flatMap P) = parity w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [List.mem_cons,not_or] at hw
    rw [List.flatMap_cons,parity_append,ih hw.2,h.odd i hw.1,parity_cons,Bool.true_xor]

theorem Core.lower_zero (h : Core P) (hw : 0 ∉ w) {m} (ht : Realizes P w m) :
    parity w = false := by
  have he (x) : parity (stripe x w) = m 1 := by
    have hh : parity (sweep P x w) = m 1 := ht.2 [x]
    rw [sweep_stripe,h.eq (fun hx => hw (Terminal.stripe_sub _ _ _ hx))] at hh
    exact hh
  have heq := (he false).trans (he true).symm
  have hh := stripe_lengths w
  simp only [parity,decide_eq_decide] at heq
  simp [parity]; omega

theorem Core.count (h : Core P) {u : W} (ht : Realizes P (u.flatMap P) zero) :
    u.count 0 % 2 = u.length % 2 := by
  have hw : parity (u.flatMap P) = false := ht.2 []
  have aux (w : W) : parity (w.flatMap P) =
      (parity w ^^ decide (w.count 0 % 2 = 1)) := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      rw [List.flatMap_cons,parity_append,parity_cons,ih]
      by_cases e : i = 0
      · rw [e,h.even,List.count_cons_self]
        rw [show decide ((w.count 0 + 1)%2=1) = !decide (w.count 0 % 2 = 1) by
          apply Bool.eq_iff_iff.mpr; simp; omega]
        simp
      · simp [List.count_cons_of_ne e,h.odd _ (Ne.symm e)]
  rw [aux] at hw
  have hh := (by decide : ∀ a b : Bool, (a ^^ b) = false → a = b) _ _ hw
  simp [parity] at hh
  omega

theorem Core.success (h : Core P) (h4 : TokenLength P zero 4)
    {u : W} (ho : u.length % 2 = 1) (ht : Realizes P (u.flatMap P) zero) : HasClass P .II := by
  have ha : LengthGcd (TokenLength P zero) 1 := by
    refine ⟨fun n _ => Nat.one_dvd n,fun d hd => ?_⟩
    have h₄ := hd _ h4
    have hn := hd _ (show TokenLength P zero u.length from ⟨u,rfl,ht⟩)
    have he : d = 1 ∨ d = 2 ∨ d = 4 := by
      have hx := Nat.le_of_dvd (by decide : 0 < 4) h₄
      rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
        first | decide | contradiction
    rcases he with rfl|rfl|rfl
    · decide
    · omega
    · omega
  obtain ⟨m,hm,hz⟩ := (nonzero_iff_gcd_one P).mpr ha
  apply Binary.classII (spectrum_pulse hm hz)
  rintro k ⟨w,hw⟩
  have hs := realizes_step hw false
  have hx : 0 ∉ sweep P false w := by rw [sweep_stripe]; exact h.noC _
  exact (hw.2 [false]).symm.trans (h.lower_zero hx hs)

theorem no_odd (h : ∀ u : W, Realizes P (u.flatMap P) zero → u.length % 2 = 0) :
    HasClass P .I := by
  apply Binary.classI
  intro hp
  obtain ⟨k,⟨u,hu,hh⟩,⟨v,hv,hv'⟩⟩ := (pulse_iff_consecutive P).mp hp
  have := h u hh
  have := h v hv'
  omega

end ClockSpectra.OddPair
