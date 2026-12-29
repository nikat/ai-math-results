import ClockSpectra.EqualAffineParity

/-! The necessary valuation condition and the vanishing of all
suffix translations when the two directed gaps differ. -/
namespace ClockSpectra.EqualAffine

def K (P : Rules) := 2*(D P + delta P) + 3*err P

theorem factor2 (x : Int) (hx : x ≠ 0) : ∃ n : Nat, ∃ k : Int, x = 2^n*(1+2*k) := by
  by_cases he : x%2 = 1
  · exact ⟨0,x/2,by rw [Int.pow_zero,Int.one_mul];omega⟩
  obtain ⟨n,k,hk⟩ := factor2 (x/2) (by omega)
  refine ⟨n+1,k,?_⟩
  rw [Int.pow_succ,Int.mul_right_comm,← hk]
  omega
termination_by x.natAbs

theorem divide_odd {x y : Int} (hy : y%2 = 1) (n : Nat) (hd : (2:Int)^n ∣ x*y) :
    (2:Int)^n ∣ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨k,hk⟩ := hd
    rw [Int.pow_succ,Int.mul_right_comm] at hk
    have hm := Int.mul_emod x y 2
    rw [hy,Int.mul_one] at hm
    have he : x = x/2 * 2 := by omega
    have hx := Int.eq_of_mul_eq_mul_right (show (2:Int) ≠ 0 by decide)
      (show x/2 * y * 2 = 2^n*k*2 by grind)
    obtain ⟨t,ht⟩ := ih (x := x/2) ⟨k,hx⟩
    exact ⟨t,by rw [Int.pow_succ,Int.mul_right_comm,← ht,← he]⟩

variable {P : Rules} {n : Nat} {w : W} {m : Mask}

theorem Layout.odd_gap (h : Layout P) (r : Bool) : gap P r % 2 = 1 := by
  unfold gap pos;rw [h.flip];cases he : bit P r false <;> simp <;> omega

theorem Layout.level (h : Layout P) (hd : delta P % 2 = 1) (he : err P ≠ 0) :
    ∃ n, Level P n := by
  have ha := h.odd_gap false
  have hb := h.odd_gap true
  have hp : err P % 2 = 0 := by unfold err;omega
  obtain ⟨n,k,hk⟩ := factor2 (err P / 2) (by omega)
  refine ⟨n,h,by unfold D;omega,hd,k,?_⟩
  rw [Int.pow_succ,Int.mul_right_comm,← hk];omega

theorem odd_identity (h : Singleton.nonzero P) :
    ∃ w : W, IdWord P w ∧ w.length % 2 = 1 := by
  obtain ⟨j,⟨w,hw,h₁⟩,⟨u,hu,h₂⟩⟩ := (pulse_iff_consecutive P).mp h.pulse_mem
  by_cases he : j%2 = 1
  · exact ⟨w,h₁,by omega⟩
  · exact ⟨u,h₂,by omega⟩

theorem Level.necessary (h : Level P n) (hp : Singleton.nonzero P) :
    ∃ a b : Int, a%2 = 1 ∧ b%2 = 1 ∧ 2*(D P + delta P)*a = 2^(n+1)*b := by
  obtain ⟨w,hw,ho⟩ := odd_identity hp
  have hs := h.length_parity hw
  have ht := h.balance hw
  obtain ⟨k,hk⟩ := h.identity_eq hw
  obtain ⟨u,hu,he⟩ := odd_factor (odd_power h.odd 2) (odd_power h.den 2) (arity w/2)
  rw [← Int.pow_mul,← Int.pow_mul,show 2*(arity w/2) = arity w by omega] at hu
  refine ⟨delta P*u,-((w.count 2 : Int)+2*k),odd_mul h.diff (by omega),by omega,?_⟩
  unfold half at hk
  rw [Int.pow_succ] at hk
  rw [show (num P)^2 - (D P)^2 = 4*(D P + delta P)*delta P by
      unfold num; rw [Int.pow_succ _ 1,Int.pow_succ _ 1,Int.pow_one,Int.pow_one];grind] at hu
  grind

theorem Level.divisibility (h : Level P n) (hp : Singleton.nonzero P) :
    (2:Int)^(n+2) ∣ K P := by
  obtain ⟨a,b,ha,hb,he⟩ := h.necessary hp
  obtain ⟨k,hk⟩ := h.first
  have hv : b+3*(1+2*k)*a = 2*((b+3*(1+2*k)*a)/2) := by
    have hm := odd_mul (x := 1+2*k) (by omega) ha
    rw [Int.mul_assoc];omega
  apply divide_odd ha
  refine ⟨(b+3*(1+2*k)*a)/2,?_⟩
  unfold K
  rw [Int.pow_succ];grind

theorem Level.four (h : Level P n) (hp : Singleton.nonzero P) :
    err P % 4 = 0 := by
  obtain ⟨k,hk⟩ := h.divisibility hp
  rw [Int.pow_succ,Int.pow_succ,Int.mul_right_comm,Int.mul_right_comm _ _ k] at hk
  have := h.den
  have := h.diff
  unfold K at hk
  omega

theorem Level.suffix (h : Level P n) (hp : Singleton.nonzero P)
    (hw : Realizes P (w.flatMap P) m) : m = zero := by
  have ht : arity w % 2 = 0 := by
    apply Classical.byContradiction
    intro hn
    have hm : m 0 = true := by
      cases e : m 0
      · exact False.elim (hn ((h.root_even hw).mp e))
      · rfl
    obtain ⟨k,hk⟩ := h.equation hw
    obtain ⟨u,hu,he⟩ := odd_factor h.odd (y := -D P) (by have := h.den;omega) (arity w)
    have hneg (j : Nat) : (-D P)^(2*j) = D P^(2*j) := by
      rw [Int.pow_mul,Int.pow_mul,Int.pow_succ _ 1,Int.pow_succ _ 1,Int.pow_one,Int.pow_one,
        Int.neg_mul_neg]
    have hv : (-D P)^arity w = -(D P ^ arity w) := by
      rw [show arity w = 2*(arity w/2)+1 by omega,Int.pow_succ,Int.pow_succ,hneg,
        Int.mul_neg]
    simp only [hm,ite_true,Int.neg_one_mul] at hk
    rw [hv,show num P - -D P = 2*(D P+delta P) by unfold num;omega] at hu
    obtain ⟨a,b,ha,hb,hab⟩ := h.necessary hp
    have hd := divide_odd (x := 2*(D P+delta P)) (y := u) (by omega) (n+2)
      ⟨-((w.count 2 : Int)+2*k),by unfold half at hk;grind⟩
    obtain ⟨l,hl⟩ := hd
    rw [Int.pow_succ] at hl
    have eq := Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero (by decide : (2:Int) ≠ 0))
      (show (2:Int)^(n+1)*b = 2^(n+1)*(2*(l*a)) by grind)
    omega
  funext i
  induction i generalizing w m with
  | zero => exact (h.root_even hw).mpr ht
  | succ i ih =>
    have hs : Realizes P ((child P w false).flatMap P) (shift m) := by
      unfold child;rw [← sweep_stripe];exact realizes_step hw false
    exact ih hs (by rw [h.arity_child];exact ht)

theorem Level.possible (h : Level P n) : HasClass P .I ∨ HasClass P .II := by
  by_cases hp : Singleton.nonzero P
  · right
    apply Singleton.yes_class hp
    rintro _ _ ⟨w,_,hw⟩
    exact h.suffix hp hw
  · exact .inl (Singleton.no_class hp)

end ClockSpectra.EqualAffine
