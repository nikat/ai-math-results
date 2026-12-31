import Std

/-!
# Integer descent for pairs of section statistics

The first statistic is determined by the second statistics on the word
and its children. Each of these is twice a first statistic one level down.
The deterministic case uses the same argument on a quadratic form.
-/
namespace ClockSpectra.Stationary

abbrev Family := Int → Int → Prop

theorem descent (H : Family) (p q : Int)
    (step : ∀ a b, H a b → ∃ x y w z, H x y ∧ H w z ∧ b = 2*x ∧
      a = p*b + q*(y+z))
    (a b : Int) (h : H a b) : a = 0 ∧ b = 0 := by
  have every (n : Nat) : ∀ a b, H a b → (2 : Int)^n ∣ a := by
    induction n with
    | zero => simp
    | succ n ih =>
      have aux (a b : Int) (hab : H a b) : (2 : Int)^(n+1) ∣ b := by
        obtain ⟨x,y,_,_,hx,_,he,_⟩ := step _ _ hab
        rw [he,Int.pow_succ,Int.mul_comm]
        exact Int.mul_dvd_mul_left _ (ih _ _ hx)
      intro a b hab
      obtain ⟨x,y,w,z,hx,hw,_,he⟩ := step _ _ hab
      rw [he]
      exact Int.dvd_add (Int.dvd_mul_of_dvd_right (aux _ _ hab))
        (Int.dvd_mul_of_dvd_right (Int.dvd_add (aux _ _ hx) (aux _ _ hw)))
  have vanishes (a b : Int) (hab : H a b) : a = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (every a.natAbs a b hab)
    rw [Int.natAbs_pow]
    exact Nat.lt_two_pow_self
  obtain ⟨x,y,_,_,hx,_,he,_⟩ := step _ _ h
  exact ⟨vanishes _ _ h,by rw [he,vanishes _ _ hx,Int.mul_zero]⟩

theorem lattice (H : Family) (t : Int)
    (step : ∀ a b, H a b → ∃ x y z, H x y ∧ H x z ∧ 2*x = b ∧ y+z = -t*b - a)
    (a b : Int) (h : H a b) : a = 0 ∧ b = 0 := by
  apply descent H (-t) (-1) _ a b h
  intro i j hij
  obtain ⟨x,y,z,hx,hz,hj,he⟩ := step i j hij
  exact ⟨x,y,x,z,hx,hz,hj.symm,by omega⟩

theorem contraction (H : Family) (t : Int) (ht : t = 1 ∨ t = 2)
    (step : ∀ a b, H a b → ∃ x y, H x y ∧ 2*x = b ∧ 2*y = -t*b - 2*a)
    (a b : Int) (h : H a b) : a = 0 ∧ b = 0 := by
  let f := fun i j : Int => 2*i^2+t*i*j+j^2
  let K : Family := fun u v => ∃ i j, H i j ∧ f i j = u ∧ f i j = v
  have he : f a b = 0 := by
    refine (descent K 0 1 ?_ _ _ ⟨a,b,h,rfl,rfl⟩).1
    rintro _ _ ⟨i,j,hij,rfl,rfl⟩
    obtain ⟨x,y,hxy,hx,hy⟩ := step _ _ hij
    have hn : f i j = 2*f x y := by unfold f; grind
    have hk : K (f x y) (f x y) := ⟨x,y,hxy,rfl,rfl⟩
    exact ⟨_,_,_,_,hk,hk,hn,by omega⟩
  unfold f at he
  have hp := Int.sq_nonneg (2*a+t*b)
  have ha := Int.sq_nonneg a
  have hb := Int.sq_nonneg b
  have hz : a^2 = 0 := by rcases ht with rfl|rfl <;> grind
  have h1 : a = 0 := Classical.byContradiction (fun hn => Int.pow_ne_zero hn hz)
  subst a
  simp at he
  exact ⟨rfl,Classical.byContradiction (fun hn => Int.pow_ne_zero hn he)⟩

end ClockSpectra.Stationary
