import MSSC.PackProfileDispatch
import MSSC.PackRoundSchedule

/-! The number of address bits grows with the filter width.
Bounding them jointly avoids a factor of two to the address width
when a short prefix is used. -/
namespace MSSC.Edition2.Profile
open Covering.Quota

def dispatchExtra (n digit : ℕ) := 12*Rounds.h n + 16*(n+1)/digit

namespace Sample
noncomputable section
variable {D : Design} (s : Sample D) {j : ℕ}

theorem K_power : s.K ≤ 2^s.k0 := by
  rw [k0,Nat.pow_add,Nat.mul_comm s.b,Nat.pow_mul]
  exact Nat.mul_le_mul (ways_le ..) (Nat.pow_le_pow_left (ways_le ..) _)

theorem k0_bound : s.k0 ≤ s.n := by
  have h := s.full_length
  rw [Nat.mul_comm _ s.b,Nat.mul_add,back,Rows.form_length,Nat.add_zero] at h
  unfold k0
  omega

theorem K_bits : s.K.log2 ≤ s.k0 :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.log2_self_le s.K_pos.ne').trans s.K_power)

theorem K_log2_le : s.K.log2 ≤ s.n := s.K_bits.trans s.k0_bound

theorem t_log2 : s.t ≤ s.K.log2 := min_le_right ..

theorem dispatch_depth (step : j ≤ Rounds.jMax s.n s.K) :
    s.d + Rounds.e s.n j + s.b + 1 ≤ 16*(s.n+1) := by
  have blocks := (Nat.le_mul_of_pos_right _ s.Lpos).trans s.bl
  have dense : s.d ≤ s.n := (Nat.le_add_left ..).trans s.counts
  have := Rounds.e_le s.K_log2_le step
  have := s.K_log2_le
  have := Rounds.h_le s.n
  omega

theorem dispatch_offsets (step : j ≤ Rounds.jMax s.n s.K) (digit : ℕ) :
    4^j ≤ 2^dispatchExtra s.n digit := by
  change (2^2)^j ≤ _
  rw [← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have := Rounds.rounds_le s.K_log2_le
  have := Rounds.h_pos s.n
  apply Nat.le_trans _ (Nat.le_add_right ..)
  omega

def stepTensor (j digit : ℕ) :=
  let e := Rounds.e s.n j
  2^(s.d+e+(s.d+e+s.b+1)/digit)*(2^s.phi)^s.b

theorem tensor_peak (step : j ≤ Rounds.jMax s.n s.K) (digit : ℕ) :
    s.stepTensor j digit ≤ 2^(s.b*s.phi+s.d+s.k0) * 2^dispatchExtra s.n digit := by
  dsimp only [stepTensor,dispatchExtra]
  rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add,Nat.mul_comm s.phi]
  apply Nat.pow_le_pow_right (by decide)
  have := Rounds.e_le s.K_log2_le step
  have := s.K_bits
  have := Nat.div_le_div_right (c:=digit) (s.dispatch_depth step)
  omega

theorem tensor_joint (step : j ≤ Rounds.jMax s.n s.K) (digit : ℕ) :
    2^(s.a-Rounds.tau s.n s.K s.t j-s.b*s.saved) * s.stepTensor j digit ≤
      2^(s.b*s.phi+s.d) * s.K * 2^s.loose * 2^dispatchExtra s.n digit := by
  have le := Nat.log2_self_le s.K_pos.ne'
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ le)))
  dsimp only [stepTensor,dispatchExtra,loose]
  rw [← Nat.pow_mul,Nat.mul_comm s.phi]
  simp only [← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := Rounds.joint s.t_log2 s.K_log2_le step
  have := Rounds.tau_le s.n s.K s.t j
  have := Nat.div_le_div_right (c:=digit) (s.dispatch_depth step)
  omega

end
end Sample
end MSSC.Edition2.Profile
