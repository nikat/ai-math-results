import MSSC.Schedule

/-!
The balanced schedule for the joint filter. The minimum positive number
of stages J satisfies K ≤ 2^(J*J), so for positive K it is exactly the
maximum of one and the ceiling of the square root of log₂ K. The bit
budget is the least integer sufficient for the joint potential. For
K = 0 we use a single stage of width zero.
-/
namespace MSSC.Joint

def stages (K : Nat) := (K-1).log2.sqrt + 1

def budget (K : Nat) :=
  if K = 0 then 0 else (2*K*(stages K+1)-1).log2 + 1

def bits (K : Nat) : List Nat :=
  let j := stages K
  let B := budget K
  List.replicate (B%j) (B/j+1) ++ List.replicate (j-B%j) (B/j)

theorem stages_pos (K : Nat) : 0 < stages K := Nat.succ_pos _

theorem stages_suffice (K : Nat) : K ≤ 2^(stages K * stages K) := by
  have lower : K-1 < 2^(stages K * stages K) :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (Nat.lt_succ_sqrt _))
  omega

theorem stages_min {K j : Nat} (hj : 0 < j) (h : K ≤ 2^(j*j)) : stages K ≤ j := by
  by_cases hK : K ≤ 1
  · rw [stages,Nat.sub_eq_zero_of_le hK]; exact hj
  have lt : (K-1).log2 < j*j := (Nat.log2_lt (by omega)).mpr (by omega)
  apply Nat.le_of_not_gt
  intro bad
  have le : j ≤ (K-1).log2.sqrt := Nat.le_of_lt_succ bad
  exact Nat.not_le_of_gt lt (Nat.le_trans (Nat.mul_le_mul le le) (Nat.sqrt_le _))

theorem stages_bound {K n : Nat} (h : K ≤ 2^n) : stages K ≤ n.sqrt+1 :=
  stages_min (Nat.succ_pos _) (Nat.le_trans h
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (Nat.lt_succ_sqrt n))))

theorem budget_spec (K t : Nat) :
    budget K ≤ t ↔ 2*K*(stages K+1) ≤ 2^t := by
  by_cases hK : K = 0
  · simp [budget,hK]
  have hp := Nat.mul_le_mul_left (2*K) (Nat.succ_pos (stages K))
  rw [Nat.mul_one] at hp
  have hB : 2*K*(stages K+1)-1 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt
    (Nat.lt_of_lt_of_le (by omega : 1 < 2*K) hp))
  rw [budget,ite_eq_right hK,Nat.succ_le_iff,Nat.log2_lt hB]
  omega

theorem bits_length (K : Nat) : (bits K).length = stages K := by
  simp only [bits,List.length_append,List.length_replicate]
  exact Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt _ (stages_pos _)))

theorem bits_sum (K : Nat) : (bits K).sum = budget K := by
  simp only [bits,List.sum_append,List.sum_replicate_nat,Nat.mul_add,Nat.mul_one]
  rw [Nat.sub_mul]
  have le := Nat.mul_le_mul_right (budget K / stages K)
    (Nat.le_of_lt (Nat.mod_lt (budget K) (stages_pos K)))
  have eq := Nat.div_add_mod (budget K) (stages K)
  omega

theorem bits_balanced {K b : Nat} (h : b ∈ bits K) :
    b = budget K / stages K ∨ b = budget K / stages K + 1 := by
  rcases List.mem_append.mp h with h|h
  · exact .inr (List.mem_replicate.mp h).2
  · exact .inl (List.mem_replicate.mp h).2

theorem bits_suffice (K : Nat) : 2*K*((bits K).length+1) ≤ 2^(bits K).sum := by
  rw [bits_length,bits_sum]
  exact (budget_spec K _).mp (Nat.le_refl _)

theorem budget_bound {K u : Nat} (h : K ≤ 2^u) : budget K ≤ u + 1 + stages K := by
  apply (budget_spec _ _).mpr
  rw [Nat.pow_add,Nat.pow_succ,Nat.mul_comm (2^u)]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 h) Nat.lt_two_pow_self

def bitLoss (n : Nat) := n.sqrt + 3

theorem bitLoss_sublinear : Schedule.Sublinear bitLoss := by
  have small : Schedule.Sublinear Nat.sqrt := Schedule.sqrtLogSublinear.mono (by
    intro n
    exact Nat.le_trans (Nat.le_succ _)
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  exact small.add (Schedule.constSublinear 3)

theorem bits_overhead {K n : Nat} (h : K ≤ 2^n) :
    (bits K).sum ≤ K.log2 + bitLoss n := by
  rw [bits_sum,bitLoss]
  have b := budget_bound (Nat.le_of_lt (Nat.lt_log2_self (n:=K)))
  have j := stages_bound h
  omega

theorem bits_size {K n : Nat} (h : K ≤ 2^n) :
    (bits K).length ≤ n.sqrt + 1 ∧ ∀ b ∈ bits K, b ≤ n.sqrt + 3 := by
  have j := stages_bound h
  rw [bits_length]
  refine ⟨j,?_⟩
  intro b hb
  have B := budget_bound (stages_suffice K)
  have pos := stages_pos K
  have cap : budget K ≤ stages K * (stages K + 2) := by rw [Nat.mul_add]; omega
  rcases List.mem_append.mp hb with hb|hb
  · obtain ⟨ne,rfl⟩ := List.mem_replicate.mp hb
    have eq := Nat.div_add_mod (budget K) (stages K)
    have lt : budget K / stages K < stages K + 2 := by
      apply Nat.lt_of_not_ge
      intro bad
      have le := Nat.mul_le_mul_left (stages K) bad
      omega
    omega
  · rw [(List.mem_replicate.mp hb).2]
    exact Nat.le_trans (Nat.div_le_of_le_mul cap) (by omega)

#guard bits 0 == [0]
#guard bits 1 == [2]
#guard bits 2 == [3]
#guard bits 3 == [3,2]

end MSSC.Joint
