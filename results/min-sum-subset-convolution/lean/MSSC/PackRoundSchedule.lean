import MSSC.Schedule

/-! Use the same width at every filtering step. The last step has
strictly more bits than the significant length of the cut count.
This eliminates the special remainder case, even at K = 1. -/
namespace MSSC.Edition2.Rounds

def h (n : Nat) := n.sqrt+1
def jMax (n K : Nat) := (K.log2+1)/h n+1
def d (n j : Nat) := j*h n
def e (n j : Nat) := d n j+5*j
def tau (n K t j : Nat) := min t (d n j-(K.log2-t))

theorem h_pos (n : Nat) : 0 < h n := Nat.succ_pos _
theorem h_le (n : Nat) : h n ≤ n+1 := by
  by_cases z : n.sqrt = 0
  · simp [h,z]
  have a := Nat.mul_le_mul_left n.sqrt (show 1 ≤ n.sqrt by omega)
  rw [Nat.mul_one] at a
  exact Nat.succ_le_succ (Nat.le_trans a (Nat.sqrt_le n))

theorem sublinear : Schedule.Sublinear h :=
  Schedule.sqrtLogSublinear.mono fun n => by
    unfold h
    rw [Nat.mul_add,Nat.mul_one]
    omega

variable {n K j t : Nat}

theorem rounds_le (a : K.log2 ≤ n) : jMax n K ≤ h n+1 := by
  have b : K.log2+1 ≤ h n*h n :=
    Nat.le_trans (Nat.succ_le_succ a) (Nat.lt_succ_sqrt n)
  have p := h_pos n
  apply Nat.succ_le_succ
  exact (Nat.div_le_iff_le_mul p).mpr (by omega)

theorem jMax_le (a : K.log2 ≤ n) : jMax n K ≤ n.sqrt+3 :=
  Nat.le_trans (rounds_le a) (by unfold h; omega)

theorem d_step (n j : Nat) : d n (j+1) = d n j + h n := Nat.succ_mul _ _

theorem d_last (n K : Nat) : K.log2+1 < d n (jMax n K) :=
  (Nat.div_lt_iff_lt_mul (h_pos n)).mp (Nat.lt_succ_self _)

theorem last (n K : Nat) : 2*K ≤ 2^d n (jMax n K) := by
  have a := Nat.pow_le_pow_right (Nat.succ_pos 1) (d_last n K)
  change 2^((K.log2+1)+1) ≤ 2^d n (jMax n K) at a
  rw [Nat.pow_succ] at a
  have := Nat.lt_log2_self (n:=K)
  omega

theorem d_le (u : j ≤ jMax n K) : d n j ≤ K.log2+1+h n := by
  have m := Nat.mul_le_mul_right (h n) u
  rw [jMax,Nat.succ_mul] at m
  exact Nat.le_trans m (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)

theorem tau_le (n K t j : Nat) : tau n K t j ≤ t := Nat.min_le_left ..

theorem tau_last (n K : Nat) (u : t ≤ K.log2) : tau n K t (jMax n K) = t := by
  have := d_last n K
  unfold tau
  omega

theorem tau_mono (n K t : Nat) {i j : Nat} (a : i ≤ j) : tau n K t i ≤ tau n K t j := by
  have b : d n i ≤ d n j := Nat.mul_le_mul_right _ a
  unfold tau
  omega

theorem e_le (a : K.log2 ≤ n) (u : j ≤ jMax n K) : e n j ≤ K.log2+12*h n := by
  have := rounds_le a
  have := d_le u
  have := h_pos n
  unfold e
  omega

theorem joint (z : t ≤ K.log2) (a : K.log2 ≤ n) (u : j ≤ jMax n K) :
    e n j + t ≤ K.log2 + tau n K t j + 12*h n := by
  have := rounds_le a
  have := d_le u
  have := h_pos n
  unfold tau e
  omega

theorem moving (p : 0 < tau n K t j) : K*2^tau n K t j ≤ 2^(t+1+d n j) := by
  have b : K.log2+1 + tau n K t j ≤ t+1+d n j := by
    unfold tau at *
    omega
  apply Nat.le_trans _ (Nat.pow_le_pow_right (Nat.succ_pos 1) b)
  rw [Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_log2_self)

end MSSC.Edition2.Rounds
