import MSSC.ProfileRateRoom

/-! Prescribing the colour totals on disjoint sets only decreases the
number of admissible words. This also covers empty sets. -/
namespace MSSC.Edition2.Profile
noncomputable section
open Mass
variable {D : Design}

open MSSC.Covering.Quota

private theorem ways_longer (m q n : ℕ) : ways m q ≤ ways (m+n) q := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    cases q with
    | zero => simp
    | succ q =>
      rw [← Nat.add_assoc,ways_succ]
      exact ih.trans (Nat.le_add_right ..)

theorem ways_product (m q n k : ℕ) :
    ways m q * ways n k ≤ ways (m+n) (q+k) := by
  induction n generalizing k with
  | zero => cases k <;> simp [ways]
  | succ n ih =>
    cases k with
    | zero =>
      rw [ways_nil,mul_one,add_zero]
      exact ways_longer ..
    | succ k =>
      rw [ways_succ n k,Nat.mul_add,← Nat.add_assoc m,← Nat.add_assoc q,ways_succ (m+n) (q+k)]
      exact Nat.add_le_add (ih (k+1)) (ih k)

theorem triples_product (a b c x y z : ℕ) :
    triples a b c * triples x y z ≤ triples (a+x) (b+y) (c+z) := by
  simp only [triples,Binary.Site.mass]
  rw [mul_mul_mul_comm,
    show a+x+(b+y)+(c+z)=a+b+c+(x+y+z) by omega,show b+y+(c+z)=b+c+(y+z) by omega]
  exact Nat.mul_le_mul (ways_product ..) (ways_product ..)

theorem triples_pow (a b c n : ℕ) :
    triples a b c ^ n ≤ triples (n*a) (n*b) (n*c) := by
  induction n with
  | zero =>
    rw [pow_zero,zero_mul,zero_mul,zero_mul]
    exact triples_pos ..
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul,Nat.succ_mul,Nat.succ_mul]
    exact (Nat.mul_le_mul_right _ ih).trans (triples_product ..)

namespace Sample
variable (s : Sample D)

theorem A_count : s.pre * s.suf * s.letter ^ s.b ≤ s.pop := by
  have a := triples_product s.I s.J s.Z s.X s.Y s.W
  have b := triples_pow s.h1 s.h2 s.z3 s.b
  have e := (Nat.mul_le_mul a b).trans (triples_product ..)
  have t := (Nat.mul_le_mul_right (triples s.free 0 0) e).trans (triples_product ..)
  rw [add_zero,add_zero,s.sizes.1,s.sizes.2.1,s.sizes.2.2] at t
  exact (Nat.le_mul_of_pos_right _ (triples_pos ..)).trans t

theorem Q_count : s.left*s.right ≤ s.letter := by
  have h := triples_product s.z1 s.z2 s.z3 s.x1 s.x2 0
  rw [triples_zero,add_zero] at h
  unfold letter h1 h2 Recipe.h1 Recipe.h2
  rw [Nat.mul_add,Nat.mul_add]
  exact h

theorem A_one : 1 ≤ s.A := by
  have a := s.pre_pos
  have b := s.suf_pos
  have c := s.letter_pos
  unfold A
  rw [le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast s.A_count

theorem Q_one : 1 ≤ s.Q := by
  have a := s.left_pos
  have b := s.right_pos
  unfold Q
  rw [le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast s.Q_count

end Sample

end
end MSSC.Edition2.Profile
#print axioms MSSC.Edition2.Profile.Sample.A_one
