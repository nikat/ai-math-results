import Std

/-!
The stationary quotient can be controlled by two integer-valued statistics.
In the deterministic case a block of three or four iterates contracts an
integer norm. In the other case the first statistic is always equal on the
two children, and the second-order recurrence lifts divisibility indefinitely.
-/
namespace ClockSpectra.Stationary

abbrev Family := Int → Int → Prop

theorem contraction (H : Family) (t : Int) (ht : t = 1 ∨ t = 2)
    (step : ∀ a b, H a b → ∃ x y, H x y ∧ 2*x = b ∧ 2*y = -t*b - 2*a)
    (a b : Int) (h : H a b) : a = 0 ∧ b = 0 := by
  suffices ∀ n : Nat, ∀ a b, H a b → a.natAbs + b.natAbs < n → a = 0 ∧ b = 0 from
    this _ a b h (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro a b hab hn
    obtain ⟨x,y,hxy,hx,hy⟩ := step _ _ hab
    obtain ⟨p,q,hpq,hp,hq⟩ := step _ _ hxy
    obtain ⟨r,s,hrs,hr,hs⟩ := step _ _ hpq
    by_cases hz : a = 0 ∧ b = 0
    · exact hz
    rcases ht with rfl|rfl
    · have e : 8*r = 2*a-b ∧ 8*s = 2*a+3*b := by omega
      have := ih r s hrs (by clear hx hy hp hq hr hs; omega)
      omega
    · obtain ⟨u,v,huv,hu,hv⟩ := step _ _ hrs
      have e : 4*u = -a ∧ 4*v = -b := by omega
      have := ih u v huv (by clear hx hy hp hq hr hs hu hv; omega)
      omega

theorem lattice (H : Family) (t : Int)
    (step : ∀ a b, H a b → ∃ x y z, H x y ∧ H x z ∧ 2*x = b ∧ y+z = -t*b - a)
    (a b : Int) (h : H a b) : a = 0 ∧ b = 0 := by
  have every (n : Nat) : ∀ a b, H a b → (2 : Int)^n ∣ a := by
    induction n with
    | zero => simp
    | succ n ih =>
      have aux (a b : Int) (hab : H a b) : (2 : Int)^(n+1) ∣ b := by
        obtain ⟨x,y,_,hx,_,he,_⟩ := step _ _ hab
        rw [← he,Int.pow_succ,Int.mul_comm]
        exact Int.mul_dvd_mul_left _ (ih _ _ hx)
      intro a b hab
      obtain ⟨x,y,z,hx,hy,_,he⟩ := step _ _ hab
      rw [show a = -t*b - (y+z) by omega]
      exact Int.dvd_sub (Int.dvd_mul_of_dvd_right (aux _ _ hab))
        (Int.dvd_add (aux _ _ hx) (aux _ _ hy))
  have vanishes (a b : Int) (hab : H a b) : a = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (every a.natAbs a b hab)
    rw [Int.natAbs_pow]
    exact Nat.lt_two_pow_self
  obtain ⟨x,y,_,hx,_,he,_⟩ := step _ _ h
  exact ⟨vanishes _ _ h,by rw [← he,vanishes _ _ hx,Int.mul_zero]⟩

end ClockSpectra.Stationary
