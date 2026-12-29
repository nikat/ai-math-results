import ClockSpectra.StationaryCore

/-!
Odd determinant descent for split two-copy sources. The first
statistic agrees on siblings, whereas the sum of their second statistics
is prescribed by a monic quadratic recurrence with odd constant term.
An elementary divisibility lift replaces passage to a completed group.
-/
namespace ClockSpectra.OddSink
open Profile Pump Stationary

theorem lift_odd {d a : Int} {n : Nat} (hd : d % 2 = 1)
    (ha : (2 : Int)^n ∣ a) (he : (2 : Int)^(n+1) ∣ d*a) :
    (2 : Int)^(n+1) ∣ a := by
  have h2 : (2 : Int)^(n+1) ∣ 2*a := by
    rw [Int.pow_succ,Int.mul_comm]
    exact Int.mul_dvd_mul_left _ ha
  have hn : (2 : Int)^(n+1) ∣ (d/2) * (2*a) := Int.dvd_mul_of_dvd_right h2
  have hf := Int.dvd_sub he hn
  rw [← Int.mul_assoc,← Int.sub_mul,show d - d/2*2 = 1 by omega,Int.one_mul] at hf
  exact hf

variable {P : Rules} {c : Cert} {w : W}

theorem vanish (hc : Local P c) (hd : c.d % 2 = 1)
    {b : Int} (hb : ∀ i, Balanced c.f b (P i)) (hw : IdWord P w) :
    sum c.f w = 0 := by
  have every (n : Nat) : ∀ u, IdWord P u → (2 : Int)^n ∣ sum c.f u := by
    induction n with
    | zero => simp
    | succ n ih =>
      have aux (v : W) (hv : IdWord P v) : (2 : Int)^(n+1) ∣ sum c.g v := by
        have eq := Stationary.equal (balanced_first hb v) hv
        have hs := (Stationary.split hc v).1
        rw [← hs,← eq,← Int.two_mul,Int.pow_succ,Int.mul_comm]
        exact Int.mul_dvd_mul_left _ (ih _ (child_id hv false))
      intro v hv
      apply lift_odd hd (ih v hv)
      have he := (Stationary.split hc v).2
      rw [show c.d * sum c.f v = -c.t * sum c.g v -
        (sum c.g (child P false v) + sum c.g (child P true v)) by omega]
      exact Int.dvd_sub (Int.dvd_mul_of_dvd_right (aux _ hv))
        (Int.dvd_add (aux _ (child_id hv false)) (aux _ (child_id hv true)))
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (every (sum c.f w).natAbs _ hw)
  rw [Int.natAbs_pow]
  exact Nat.lt_two_pow_self

theorem formula (d s : Int) (w : W) :
    sum (-s,d,d) w = d * (w.length : Int) - (d+s) * (w.count 0 : Int) := by
  induction w with
  | nil => simp [sum]
  | cons i w ih =>
    rw [sum,ih,List.length_cons,List.count_cons]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
      simp [atIndex,Int.mul_add] <;> omega

theorem balanced {w : W} (d s : Int)
    (h : (stripe false w).count 0 = (stripe true w).count 0) :
    Balanced (-s,d,d) d w := by
  unfold Balanced
  rw [formula,formula,h]
  have hl := stripe_lengths w
  split
  next e =>
    simp [parity] at e
    rw [show (stripe false w).length = (stripe true w).length + 1 by omega,
      Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]
    omega
  next e =>
    simp [parity] at e
    rw [show (stripe false w).length = (stripe true w).length by omega]
    omega

theorem class_of_stats {d s : Int} (hd : 0 < d) (hs : 0 < s)
    (hf : c.f = (-s,d,d)) (hc : Local P c) (ho : c.d % 2 = 1)
    (hb : ∀ i, (stripe false (P i)).count 0 = (stripe true (P i)).count 0) : HasClass P .I := by
  have multiple (n : Nat) (hn : TokenLength P zero n) : d+s ∣ d * (n : Int) := by
    obtain ⟨w,rfl,hw⟩ := hn
    have eq := vanish hc ho (b := d) (fun i => by rw [hf]; exact balanced d s (hb i)) hw
    rw [hf,formula] at eq
    exact ⟨(w.count 0 : Int),by omega⟩
  apply Binary.classI
  intro hp
  obtain ⟨n,hn,hn'⟩ := (pulse_iff_consecutive P).mp hp
  have hh := Int.dvd_sub (multiple _ hn') (multiple _ hn)
  rw [← Int.mul_sub,show ((n+1 : Nat) : Int) - (n : Int) = 1 by omega,Int.mul_one] at hh
  have := Int.le_of_dvd hd hh
  omega

end ClockSpectra.OddSink
