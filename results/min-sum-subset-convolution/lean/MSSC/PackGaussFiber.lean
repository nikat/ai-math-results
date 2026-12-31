import MSSC.PackGaussLift

/-! Every nonempty fiber of a binary map has exactly the same size,
including when either the domain or the target has dimension zero. -/
namespace MSSC.Edition2.Gauss
open Binary

def count (w e t y : Nat) : Nat :=
  (List.range (2^t)).countP fun j => act w e j t == y

theorem count_succ (w e t y : Nat) :
    count w e (t+1) y = count w e t y + count w e t (y ^^^ part w e t) := by
  unfold count
  rw [Nat.pow_succ,Nat.mul_two,List.range_add,List.countP_append,List.countP_map]
  congr 1
  · apply List.countP_congr
    intro x hx
    have h := act_top w e 0 (List.mem_range.mp hx)
    simp at h
    rw [h]
  · apply List.countP_congr
    intro x hx
    have h := act_top w e 1 (List.mem_range.mp hx)
    simp only [Nat.mul_one,Nat.mod_eq_of_lt (by decide : 1 < 2),Nat.one_mul] at h
    simp only [Function.comp_apply,beq_iff_eq,Nat.add_comm (2^t) x,h]
    constructor
    · intro h; rw [← h,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
    · intro h; rw [h,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

theorem xor_small {x y r : Nat} (hy : y < 2^r) : x ^^^ y < 2^r ↔ x < 2^r := by
  constructor
  · intro h
    simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] using Nat.xor_lt_two_pow h hy
  · exact fun h => Nat.xor_lt_two_pow h hy

theorem pivot_small {r c : Nat} (h : 2^r ≤ c) (x : Nat) :
    pivot r c x < 2^(r+1) ↔ x < 2^r ∨ x ^^^ c < 2^r := by
  have top (z : Nat) (lo : z < 2^r) : z ^^^ 2^r < 2^(r+1) := by
    rw [Nat.pow_succ]
    have := append_xor 1 lo
    rw [Nat.mul_one,Nat.xor_comm] at this
    omega
  constructor
  · intro hx
    rw [Nat.pow_succ] at hx
    by_cases lo : pivot r c x < 2^r
    · left
      rwa [← involution r c x,unchanged _ lo]
    · right
      have small : pivot r c x ^^^ 2^r < 2^r := by
        have a : pivot r c x - 2^r < 2^r := by omega
        have b := append_xor 1 a
        rw [Nat.mul_one,Nat.xor_comm] at b
        have eq : pivot r c x = (pivot r c x - 2^r) ^^^ 2^r := by omega
        rw [eq,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
        exact a
      have u := unchanged c small
      rw [pivot_xor,involution,exchange h] at u
      rwa [u]
  · rintro (lo|lo)
    · rw [unchanged _ lo,Nat.pow_succ]
      omega
    have u := top _ lo
    rw [← unchanged c lo,pivot_xor,pivot_col h,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at u
    exact u

theorem fiber (w e t y : Nat) :
    count w e t y = if code w e t y < 2^rank w e t then 2^(t-rank w e t) else 0 := by
  induction t generalizing y with
  | zero =>
    by_cases h : y = 0
    · simp [count,act,code,applyTo,rank,size,h]
    · have : ¬ y < 1 := by omega
      simp [count,act,code,applyTo,rank,size,this,Ne.symm h]
  | succ t ih =>
    rw [count_succ,ih,ih,code_xor,code_succ,rank_succ]
    have sz := rank_columns w e t
    generalize rank w e t = r at *
    unfold entry
    generalize code w e t (part w e t) = c
    generalize code w e t y = x
    by_cases hc : c < 2^r
    · rw [more,ite_eq_left hc,show pivot r c x = x by simp [pivot,hc],
        show t+1-r = t-r+1 by omega,Nat.pow_succ]
      simp only [xor_small hc]
      split <;> omega
    · rw [more,ite_eq_right hc,Nat.add_sub_add_right]
      simp only [pivot_small (Nat.le_of_not_gt hc)]
      have dis : x < 2^r → ¬ x ^^^ c < 2^r := by
        intro hx
        rw [Nat.xor_comm,xor_small hx]
        exact hc
      split <;> split <;> split <;> omega

theorem kernel (w e t : Nat) :
    (List.range (2^t)).countP (fun j => act w e j t == 0) = 2^(t-rank w e t) := by
  rw [← count,fiber,code_zero,ite_eq_left (Nat.two_pow_pos _)]

end MSSC.Edition2.Gauss
