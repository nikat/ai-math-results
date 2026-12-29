import ClockSpectra.OddGeneralCounts

/-!
# Odd determinant obstruction with no condition on the upper stripes

An odd-length identity must contain an odd number of upper tokens.
It then supplies a sequence of lower approximations. At each precision
the first statistic is proportional on identities to the number of
upper tokens. Splitting therefore doubles that statistic exactly. The
quadratic recurrence excludes the eigenvalue two, forcing vanishing.
-/
namespace ClockSpectra.OddGeneral
open Profile hiding child
open Pump Stationary OddSink

variable {P : Rules} {c : Cert} {w : W}

theorem odd_count {d s : Int} (hf : c.f = (-s,d,d)) (hc : Local P c)
    (ht : Doubles P) (hd : c.d % 2 = 1) (hd' : d % 2 = 1)
    (hw : IdWord P w) (hn : w.length % 2 = 1) : w.count 0 % 2 = 1 := by
  have aux {u : W} (hu : IdWord P u) : (2 : Int) ∣ sum c.g u := by
    have hp : parity (u.flatMap P) = false := hu.2 []
    unfold parity at hp
    simp only [decide_eq_false_iff_not] at hp
    have he : (2 : Int) ∣ ((u.flatMap P).length : Int) := by omega
    have he' : (2 : Int) ∣ ((u.flatMap P).count 0 : Int) := by rw [ht]; omega
    rw [←(Stationary.split hc u).1,child,child,split_sum,hf,formula]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_right he) (Int.dvd_mul_of_dvd_right he')
  have hf2 : (2 : Int) ∣ sum c.f w := by
    apply lift_odd (n := 0) hd (by simp)
    have he := (Stationary.split hc w).2
    rw [show c.d * sum c.f w = -c.t * sum c.g w -
      (sum c.g (child P false w) + sum c.g (child P true w)) by omega]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_right (aux hw))
      (Int.dvd_add (aux (child_id hw false)) (aux (child_id hw true)))
  rw [hf,formula] at hf2
  by_cases h : w.count 0 % 2 = 1
  · exact h
  have he : (2 : Int) ∣ (w.count 0 : Int) := by omega
  have he' : (2 : Int) ∣ d * (w.length : Int) := by
    have aux' : (2 : Int) ∣ (d+s) * (w.count 0 : Int) := Int.dvd_mul_of_dvd_right he
    have eq := Int.dvd_add hf2 aux'
    rwa [Int.sub_add_cancel] at eq
  have hh : (2 : Int) ∣ (w.length : Int) := lift_odd (n := 0) hd' (by simp) he'
  omega

theorem vanish_all {d s : Int} (hf : c.f = (-s,d,d)) (hc : Local P c)
    (ht : Doubles P) (hd : c.d % 2 = 1) (hne : 4 + 2*c.t + c.d ≠ 0)
    (hw : IdWord P w) (ho : w.count 0 % 2 = 1)
    {v : W} (hv : IdWord P v) : sum c.f v = 0 := by
  have eq {u : W} (hu : IdWord P u) : sum c.g u = 2 * sum c.f u := by
    let a := sum c.g u - 2 * sum c.f u
    obtain ⟨L,hL⟩ := slope hf hc ht hd hw ho a.natAbs
    have he : a = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (slope_doubles ht hc hL hu)
      rw [Int.natAbs_pow]
      exact Nat.lt_two_pow_self
    exact Int.sub_eq_zero.mp he
  have h := (Stationary.split hc v).2
  rw [eq (child_id hv false),eq (child_id hv true),←Int.mul_add,
    (Stationary.split hc v).1,eq hv] at h
  have hz : (4 + 2*c.t + c.d) * sum c.f v = 0 := by grind
  exact (Int.mul_eq_zero.mp hz).resolve_left hne

theorem den_eq (r : Data) : r.den = 4 + 2 * r.cert.t + r.cert.d := by
  simp only [Data.den,Data.cert,Data.det]
  grind

abbrev Shape (P : Rules) : Prop :=
  (P 0).count 0 = 2 ∧ (P 1).count 0 = 0 ∧ (P 2).count 0 = 0 ∧
  0 < (data P).den ∧ 0 < (data P).extra ∧ (data P).det % 2 = 1

def check (P : Rules) : Bool := decide (Shape P)

theorem check_sound (h : check P = true) : HasClass P .I := by
  obtain ⟨h0,h1,h2,hd,hs,ho⟩ := of_decide_eq_true h
  have ht := doubles_of_counts h0 h1 h2
  have hc := local_rule h0 h1 h2
  have he := den_eq (data P)
  change (data P).cert.d % 2 = 1 at ho
  have hd' : (data P).den % 2 = 1 := by omega
  apply Binary.classI
  intro hp
  obtain ⟨n,hn,hn'⟩ := (pulse_iff_consecutive P).mp hp
  have odd : ∃ m, TokenLength P zero m ∧ m % 2 = 1 := by
    by_cases e : n % 2 = 1
    · exact ⟨n,hn,e⟩
    · exact ⟨n+1,hn',by omega⟩
  obtain ⟨_,⟨w,rfl,hw⟩,hodd⟩ := odd
  have hw' := odd_count rfl hc ht ho hd' hw hodd
  have multiple (m : Nat) (hm : TokenLength P zero m) :
      (data P).den + (data P).extra ∣ (data P).den * (m : Int) := by
    obtain ⟨u,rfl,hu⟩ := hm
    have eq := vanish_all rfl hc ht ho (by omega) hw hw' hu
    change sum (-(data P).extra,(data P).den,(data P).den) u = 0 at eq
    rw [formula] at eq
    exact ⟨(u.count 0 : Int),by omega⟩
  have hh := Int.dvd_sub (multiple _ hn') (multiple _ hn)
  rw [←Int.mul_sub,show ((n+1 : Nat) : Int) - (n : Int) = 1 by omega,Int.mul_one] at hh
  have := Int.le_of_dvd hd hh
  omega

theorem check_complete (hp : Prune.Proper P) (he : P 0 ≠ [0,0])
    (h0 : (P 0).count 0 = 2) (h1 : (P 1).count 0 = 0) (h2 : (P 2).count 0 = 0)
    (ho : (data P).det % 2 = 1) : check P = true := by
  have hd := denominator_positive hp ho
  exact decide_eq_true (show Shape P from
    ⟨h0,h1,h2,hd,extra_positive hp hd h0 he,ho⟩)

end ClockSpectra.OddGeneral

