import MSSC.PackScale
import MSSC.PackAbsorb
import MSSC.PackFinite

/-! Convert a strict rate ratio into a lower bound after retaining
words of the correct switch count and taking the integer quotient. -/
namespace MSSC.Pack.Rates
variable {P n A b e c u v g w a d y z s h : Nat}

theorem floor_gain (ab : b ≤ a) (pu : 0 < u) (le : v ≤ g*w)
    (strict : (2*g)^P * u^P * a < v^P*b) :
    a < (w/u)^P*b := by
  have est : v ≤ g*((w/u+1)*u) :=
    Nat.le_trans le (Nat.mul_le_mul_left _ (Nat.le_of_lt
      ((Nat.div_lt_iff_lt_mul pu).mp (Nat.lt_succ_self _))))
  have t := Nat.lt_of_lt_of_le strict (Nat.mul_le_mul_right b (Nat.pow_le_pow_left est P))
  simp only [Nat.mul_pow] at t
  have r : 2^P*a < (w/u+1)^P*b := by
    apply Nat.lt_of_mul_lt_mul_right (a:=g^P*u^P)
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using t
  have pos : 0 < w/u := by
    by_cases l : w/u=0
    · rw [l,Nat.zero_add,Nat.one_pow,Nat.one_mul] at r
      have := Nat.le_mul_of_pos_left a (Nat.two_pow_pos P)
      omega
    · exact Nat.pos_of_ne_zero l
  have m := Nat.pow_le_pow_left (show w/u+1 ≤ 2*(w/u) by omega) P
  rw [Nat.mul_pow] at m
  have k := Nat.lt_of_lt_of_le r (Nat.mul_le_mul_right b m)
  rw [Nat.mul_assoc] at k
  exact Nat.lt_of_mul_lt_mul_left k

def loss (y z P A : Nat) := (2*((z+1)*(y+1)))^P * 8^A

theorem charge (n y z P A : Nat) :
    (2*((n*z+1)*(n*y+1)))^P * 8^A ≤ loss y z P A * (n+1)^(2*P) := by
  have b : ∀ j, n*j+1 ≤ (j+1)*(n+1) := by
    intro j; rw [Nat.mul_comm, Nat.succ_mul,Nat.mul_succ]; omega
  have g := Nat.mul_le_mul_left 2 (Nat.mul_le_mul (b z) (b y))
  rw [show 2*((z+1)*(n+1)*((y+1)*(n+1))) =
       2*((z+1)*(y+1))*(n+1)^2 by rw [Nat.pow_two]; ac_rfl] at g
  have h := Nat.mul_le_mul_right (8^A) (Nat.pow_le_pow_left g P)
  rw [Nat.mul_pow (2*((z+1)*(y+1))) ((n+1)^2),← Nat.pow_mul] at h
  exact Nat.le_trans h (Nat.le_of_eq (by unfold loss; ac_rfl))

theorem expand (y z c e P n : Nat) :
    ((c^z*e^y)^P)^n = (c^(n*z)*e^(n*y))^P := by
  rw [← Nat.pow_mul,Nat.mul_comm P n,Nat.pow_mul,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul]
  rw [Nat.mul_comm z n,Nat.mul_comm y n]

theorem expand2 (d s A n : Nat) :
    (d^(s*A))^n = (d^(n*s))^A := by
  rw [← Nat.pow_mul,← Nat.pow_mul,show s*A*n = n*s*A by ac_rfl]

theorem retained (pc : 0 < c) (pe : 0 < e)
    (hz : n*z=h*(c+2)) (hy : n*y=h*(e+2))
    (wins : absorbs (loss y z P A) (2*P) (lower c e y z P*(d+s)^(s*A))
      (upper c e y z P*d^(s*A)) n) :
    (8*(d+s)^(n*s))^A <
      (Exchange.width c e (n*z) (n*y) h / Exchange.cost c e (n*z) (n*y))^P * (d^(n*s))^A := by
  have w := Nat.mul_le_mul (count_lower hz) (count_lower hy)
  have ww : (c+2)^(n*z)*(e+2)^(n*y) ≤
      ((n*z+1)*(n*y+1))*Exchange.width c e (n*z) (n*y) h := by
    refine Nat.le_trans w (Nat.le_of_eq ?_)
    unfold Exchange.width
    ac_rfl
  have lim := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (charge n y z P A)) wins
  simp only [lower,upper,Nat.mul_pow,← Nat.pow_mul] at lim
  apply floor_gain (g:=_) _ (Nat.mul_pos (Nat.pow_pos pc) (Nat.pow_pos pe)) ww
  · simp only [Nat.mul_pow,← Nat.pow_mul]
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using lim
  · exact Nat.pow_le_pow_left (Nat.le_trans
      (Nat.pow_le_pow_left (Nat.le_add_right d s) _) (Nat.le_mul_of_pos_left _ (by decide))) _

end MSSC.Pack.Rates
