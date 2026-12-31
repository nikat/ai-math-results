import MSSC.ExactPrimes
import MSSC.JointBits

/-! A fixed number of equal-width stages. Three extra bits per stage
cover rounding and the factor from the number of stages. -/
namespace MSSC.ExactFilter

def bitWidth (J K : Nat) := ((K.log2 + 1) / J) + 3

def schedule (J K : Nat) := List.replicate J (bitWidth J K)

theorem enough {J : Nat} (hj : 0 < J) (K : Nat) :
    2*K*((schedule J K).length+1) ≤ 2^(schedule J K).sum := by
  rw [schedule,List.length_replicate,List.sum_replicate_nat]
  calc
    2*K*(J+1) ≤ 2*2^(K.log2+1)*2^J :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.le_of_lt Nat.lt_log2_self)) Nat.lt_two_pow_self
    _ = 2^(K.log2+1+1+J) := by
      rw [Nat.pow_add _ (K.log2+1+1) J,Nat.pow_succ _ (K.log2+1),Nat.mul_comm 2]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      rw [bitWidth,Nat.mul_add]
      have := Nat.div_add_mod (K.log2+1) J
      have := Nat.mod_lt (K.log2+1) hj
      omega

private theorem log_bound {K n : Nat} (hk : K ≤ 2^n) : K.log2 ≤ n := by
  by_cases zero : K = 0
  · simp [zero]
  have pos := Nat.two_pow_pos n
  exact Nat.le_of_lt_succ ((Nat.log2_lt zero).mpr (by rw [Nat.pow_succ]; omega))

theorem schedule_sum {J K n : Nat} (hk : K ≤ 2^n) :
    (schedule J K).sum ≤ n+1+3*J := by
  rw [schedule,List.sum_replicate_nat,bitWidth,Nat.mul_add]
  have := log_bound hk
  have := Nat.div_add_mod (K.log2+1) J
  omega

theorem trial_bound {n β J K B : Nat} (hk : K ≤ 2^n) (hb : B ≤ n+β+10) :
    limit (B*2^(bitWidth J K)) ≤ (n+β+2)^20*2^(bitWidth J K) := by
  let P := n+β+2
  let w := bitWidth J K
  have base : 2 ≤ P := by unfold P; omega
  have width : w ≤ n+4 := by
    have := log_bound hk
    have := Nat.div_le_self (K.log2+1) J
    unfold w bitWidth
    omega
  have small : B*2^w < 2^(B+w) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)
  have fourth : 8*P ≤ P^4 := by
    rw [Nat.pow_succ _ 3]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left base 3)
  have first : B ≤ P^4 := Nat.le_trans (by unfold P; omega) fourth
  have second : B+w+1 ≤ P^4 := Nat.le_trans (by unfold P; omega) fourth
  have poly : 64*B*(B+w+1) ≤ P^20 := by
    calc
      64*B*(B+w+1) ≤ P^6 * P^4 * P^4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left base 6) first) second
      _ ≤ _ := by
        rw [←Nat.pow_add,←Nat.pow_add]
        exact Nat.pow_le_pow_right (by omega) (by decide)
  calc
    limit (B*2^w) ≤ 64*(B*2^w)*(B+w+1) := limit_le small
    _ = 64*B*(B+w+1)*2^w := by rw [←Nat.mul_assoc,Nat.mul_right_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ poly

theorem schedule_bound {n β J K B : Nat} (hk : K ≤ 2^n) (hb : B ≤ n+β+10) :
    (limit (B*2^(bitWidth J K)))^J ≤ (n+β+2)^(24*J+1) * 2^n := by
  let P := n+β+2
  let w := bitWidth J K
  have base : 2 ≤ P := by unfold P; omega
  have total : w*J ≤ 3*J+1+n := by
    have bound := schedule_sum (J:=J) hk
    rw [schedule,List.sum_replicate_nat,Nat.mul_comm] at bound
    unfold w
    omega
  calc
    (limit (B*2^w))^J ≤ (P^20*2^w)^J := Nat.pow_le_pow_left (trial_bound hk hb) _
    _ = P^(20*J)*2^(w*J) := by rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul]
    _ ≤ P^(20*J)*2^(3*J+1+n) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) total)
    _ ≤ P^(20*J)*(P^(3*J+1)*2^n) := by
      rw [Nat.pow_add _ (3*J+1) n]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left base _))
    _ ≤ P^(24*J+1)*2^n := by
      rw [←Nat.mul_assoc,←Nat.pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))

end MSSC.ExactFilter
