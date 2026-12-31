import MSSC.PackRefundPriceBound

/-! The correction fits both existing dispatch allowances. The
temporary lists use two intervals of length two to the key width. -/
namespace MSSC.Edition2.Profile
noncomputable section
variable {D : Design} {c d k digit : ℕ}

namespace Sample
variable (s : Sample D)

private theorem order_factors (a b c d : ℕ) : a*b*(c*d) = a*d*(b*c) := by ac_rfl

theorem refund_time (hc : 2 ≤ c) (localC : s.localChecks c) (sized : s.Sized c d)
    (pos : 0 < k) (large : s.height k ^ 2 ≤ s.n) :
    (s.menu large).count * s.refundPrice ≤
      budget D.timeRate (d+s.height k) s.n * 2^(s.n/k+12*Rounds.h s.n) := by
  have h := mul_le_mul_of_nonneg_right (s.menu_bound pos large)
    (Nat.cast_nonneg (α:=ℝ) s.refundPrice)
  rw [mul_assoc] at h
  have nat : (s.menu large).count * s.refundPrice ≤
      s.n^s.height k * 2^(s.n/k) * (2^(12*Rounds.h s.n) * budget D.timeRate d s.n) := by
    exact_mod_cast h.trans (mul_le_mul_of_nonneg_left (s.refund_bound hc localC sized)
      (Nat.cast_nonneg _))
  rw [budget_add,Nat.pow_add]
  rw [order_factors] at nat
  exact nat.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.le_add_right ..) _)))

theorem refund_space (sized : s.Sized c d) :
    2*2^s.mp+1 ≤ budget D.spaceRate d s.n * 2^(12*Rounds.h s.n) := by
  have e : 3^s.mp ≤ budget D.spaceRate d s.n := by
    have h := sized.2.2.2.2.2.2.2.2.2.1.le
    unfold space3 at h
    exact_mod_cast h
  have r : 3 ≤ 2^(12*Rounds.h s.n) :=
    (show 3 ≤ 2^2 by decide).trans (Nat.pow_le_pow_right (by decide)
      (by have := Rounds.h_pos s.n; omega))
  apply Nat.le_trans _ (Nat.mul_le_mul e r)
  have := Nat.two_pow_pos s.mp
  have := Nat.pow_le_pow_left (show 2 ≤ 3 by decide) s.mp
  omega

end Sample

namespace Fixed
variable (F : Fixed D c digit)

theorem local_checks {s : Sample D} (same : s.N = F.base.N) : s.localChecks c := by
  obtain ⟨N,i,l,j,valid,hi,hl,hn,hN⟩ := s
  change N = F.base.N at same
  subst N
  exact F.localC

private theorem increase (a d n c w digit : ℕ) :
    budget a d n * 2^(w+12*Rounds.h n) ≤ budget a (d+c) n * 2^(w+dispatchExtra n digit) := by
  rw [budget_add]
  exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by positivity))
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.le_add_right ..) _))

theorem refund_time (hc : 2 ≤ c) (pos : 0 < k) {s : Sample D}
    (same : s.N = F.base.N) (large : s.height k ^ 2 ≤ s.n) :
    (s.menu large).count * s.refundPrice ≤ F.dispatchTime k s.n := by
  have h := s.refund_time hc (F.local_checks same) (F.sized s same) pos large
  have ht : s.height k = F.base.height k := by rw [Sample.height,Sample.kind,same];rfl
  rw [ht] at h
  exact h.trans (increase ..)

theorem refund_space {s : Sample D} (same : s.N = F.base.N) :
    2*2^s.mp+1 ≤ F.dispatchSpace s.n := by
  have h := increase D.spaceRate F.degree s.n (dispatchDegree digit (2^F.base.phi) F.K) 0 digit
  rw [Nat.zero_add,Nat.zero_add] at h
  exact (s.refund_space (F.sized s same)).trans h

theorem refund_buffers {s : Sample D} (same : s.N = F.base.N)
    (slots : List ℕ) (ok : (List.range s.n).Perm slots) (u : ℕ) :
    let v := s.pattern slots ok u
    2*2^(v.z.n+s.front.length*v.b)+1 ≤ F.dispatchSpace s.n := by
  change 2*2^(s.m+s.front.length*s.b)+1 ≤ _
  rw [s.refund_front]
  exact F.refund_space same

end Fixed
end
end MSSC.Edition2.Profile
#print axioms MSSC.Edition2.Profile.Fixed.refund_time
#print axioms MSSC.Edition2.Profile.Fixed.refund_space
