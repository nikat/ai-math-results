import MSSC.PackPointer
import MSSC.ExactSetupLog

/-! A local version of the halving loop for scalar reads. The result
register is the counter, with four temporary registers above it.
Zero has no significant bits, including for an empty array. -/
namespace MSSC.Edition2
open RAM RAM.Flow RAM.Flow.Exact
namespace Significant

def bits (n : Nat) := if n = 0 then 0 else n.log2+1

theorem bits_lt (n : Nat) : n < 2^bits n := by
  by_cases h : n = 0
  · simp [h,bits]
  · simpa [bits,h] using (Nat.lt_log2_self (n:=n))

theorem bits_le (n : Nat) : bits n ≤ n.log2+1 := by unfold bits; split <;> omega

theorem bits_div {n : Nat} (h : 0 < n) : bits n = bits (n/2)+1 := by
  by_cases big : 2 ≤ n
  · rw [bits,ite_eq_right (by omega),Nat.log2_def n,ite_eq_left big,
      bits,ite_eq_right (by omega)]
  · rw [show n = 1 by omega]
    decide

def body (r : Nat) : Cmd :=
  .seq (.op (.div (r+1) (r+1) (r+4))) (.op (.add r r (r+3)))

theorem run {m : Mem} {n r H W i : Nat}
    (ready : Addr H W (r+4)) (fit : i+bits n+2 ≤ W)
    (acc : m r = i) (arg : m (r+1) = n) (zero : m (r+2) = 0)
    (one : m (r+3) = 1) (two : m (r+4) = 2) :
    ∃ t, Eval H W (.loop (r+1) (r+2) (body r)) m t (4*bits n+1) ∧
      t r = ↑(i+bits n : Nat) ∧ (∀ j, j ≠ r → j ≠ r+1 → t j = m j) := by
  have a : Addr H W r := ready.down (by omega)
  have b : Addr H W (r+1) := ready.down (by omega)
  have c : Addr H W (r+2) := ready.down (by omega)
  have d : Addr H W (r+3) := ready.down (by omega)
  induction n using Nat.strongRecOn generalizing m i with
  | ind n ih =>
    by_cases h : n = 0
    · subst n
      exact ⟨m,.done b (by omega),acc,fun _ _ _ => rfl⟩
    have step := bits_div (Nat.pos_of_ne_zero h)
    let s := write m (r+1) (n/2 : Nat)
    let v := write s r (i+1 : Nat)
    have small : n/2 ≤ 2^bits n := by have := bits_lt n; omega
    have div := Eval.binary .div (m:=m) b b ready
      (setup_pow_data small (by omega))
      (by rw [Bin.apply,arg,two,Int.natCast_ediv]; rfl)
    have add := Eval.binary .add (m:=s) a a d (setup_nat_data (N:=i+1) (by omega))
      (by simp [Bin.apply,s,write,acc,one])
    have vz : v (r+2) = 0 := by simp [v,s,write,zero]
    obtain ⟨t,loop,out,save⟩ := @ih (n/2) (by omega) v (i+1) (by omega)
      (write_same ..) (by simp [v,s,write]) vz
      (by simp [v,s,write,one]) (by simp [v,s,write,two])
    refine ⟨t,?_,?_,?_⟩
    · rw [show 4*bits n+1 = 1+2+1+(4*bits (n/2)+1) by omega]
      exact .again b (by omega) (div.seq add) c (Int.le_of_eq vz) loop
    · rw [out,show i+1+bits (n/2) = i+bits n by omega]
    · intro j e f
      rw [save j e f]
      simp [s,v,write,e,f]

end Significant
end MSSC.Edition2
