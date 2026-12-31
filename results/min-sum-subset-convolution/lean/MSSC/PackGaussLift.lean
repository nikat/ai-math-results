import MSSC.PackGaussCoordinates

/-! A canonical preimage uses only rank-increasing input columns.
In the new coordinates every active column is a unit vector. -/
namespace MSSC.Edition2.Gauss
open Binary

theorem act_mod (w e j t : Nat) : act w e (j%2^t) t = act w e j t := by
  induction t generalizing j with
  | zero => rfl
  | succ i ih =>
    rw [act,← ih (j%_),Nat.pow_succ,Nat.mod_mul_right_mod,ih,Nat.mod_mul_right_div_self,Nat.mod_mod,act]

theorem act_top {j t : Nat} (w e b : Nat) (hj : j < 2^t) :
    act w e (j+2^t*b) (t+1) = act w e j t ^^^ (b%2*part w e t) := by
  rw [act,← act_mod w e (j+_),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hj,Nat.zero_add]

theorem pivot_col {r c : Nat} (h : 2^r ≤ c) : pivot r c c = 2^r := by
  have eq := involution r c (2^r)
  rwa [exchange h] at eq

theorem code_lift (w e t k : Nat) :
    code w e t (act w e (lift w e t k) t) = k % 2^rank w e t := by
  induction t with
  | zero => simp [act,code,applyTo,rank,size,Nat.mod_one]
  | succ t ih =>
    rw [lift_succ,act_top w e _ (lift_lt ..),code_succ,rank_succ,more,code_xor,ih]
    have h := Nat.mod_lt k (Nat.two_pow_pos (rank w e t))
    by_cases lt : entry w e t < 2^rank w e t
    · simp only [ite_eq_left lt,Nat.zero_mod,Nat.zero_mul,code_zero,Nat.xor_zero,
        unchanged _ h]
    · rw [ite_eq_right lt,ite_eq_right lt,Nat.pow_succ,Nat.mod_mul,pivot_xor,unchanged _ h]
      rcases Nat.mod_two_eq_zero_or_one (k/2^rank w e t) with bit|bit
      · simp only [bit,Nat.zero_mod,Nat.zero_mul,code_zero,unchanged _ (Nat.two_pow_pos _),
          Nat.xor_zero,Nat.mul_zero,Nat.add_zero]
      · rw [bit,Nat.mod_eq_of_lt (by decide : 1 < 2),Nat.one_mul,Nat.mul_one]
        change _ ^^^ pivot _ (entry w e t) (entry w e t) = _
        rw [pivot_col (Nat.le_of_not_gt lt),Nat.xor_comm,Nat.add_comm]
        simpa only [Nat.mul_one] using (append_xor 1 h).symm

theorem act_lift {w e t k : Nat} (hk : k < 2^rank w e t) :
    act w e (lift w e t k) t = word w e t 0 k := by
  apply code_inj (w:=w) (e:=e) (t:=t)
  rw [code_lift,Nat.mod_eq_of_lt hk,word,Nat.mul_zero,Nat.zero_add,code_decode]

theorem code_act (w e t j : Nat) :
    code w e t (act w e j t) < 2^rank w e t := by
  induction t with
  | zero => exact Nat.two_pow_pos _
  | succ t ih =>
    rw [act,code_succ,code_xor,pivot_xor,unchanged _ ih,rank_succ]
    rcases Nat.mod_two_eq_zero_or_one (j / 2^t) with b|b
    · rw [b,Nat.zero_mul,code_zero,unchanged _ (Nat.two_pow_pos _),Nat.xor_zero]
      exact Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by unfold more; split <;> omega))
    rw [b,Nat.one_mul]
    change _ ^^^ pivot _ (entry w e t) (entry w e t) < _
    unfold more
    split
    · rename_i h
      rw [unchanged _ h]
      exact Nat.xor_lt_two_pow ih h
    · rename_i h
      rw [pivot_col (Nat.le_of_not_gt h),Nat.pow_succ]
      have := append_xor 1 ih
      rw [Nat.mul_one,Nat.xor_comm] at this
      omega

theorem coset_act (w e t j : Nat) : coset w e t (act w e j t) = 0 :=
  Nat.div_eq_of_lt (code_act ..)

end MSSC.Edition2.Gauss
