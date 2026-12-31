import MSSC.FlowStep

/-! Count the binary digits of a positive integer by halving register
62 until empty. Register 63 holds the result and 60 supplies two. -/
namespace MSSC.RAM.Flow.Exact

variable {N H W : Nat} {m : Mem}

theorem setup_nat_data (bits : N+2 ≤ W) : Data W (N : Int) :=
  Nat.le_trans (Nat.add_le_add_right (Nat.log2_le_self _) 2) bits

theorem setup_pow_data {d : Nat} (le : N ≤ 2^d) (bits : d+2 ≤ W) : Data W (N : Int) := by
  have cap : Addr (2^d+1) W (2^d) := ⟨Nat.le_refl _,by rw [Nat.log2_two_pow]; exact bits⟩
  exact (cap.down le).data

private def digits (N : Nat) := if N = 0 then 0 else N.log2+1

private theorem digits_step (pos : 0 < N) : digits N = digits (N/2)+1 := by
  by_cases big : 2 ≤ N
  · rw [digits,ite_eq_right (by omega),Nat.log2_def N,ite_eq_left big,
      digits,ite_eq_right (by omega)]
  · rw [show N = 1 by omega]
    decide

private def halve : Cmd := .seq (.op (.div 62 62 60)) (.op (.add 63 63 3))

def logCmd : Cmd := .seq (.op (.literal 63 0)) (.loop 62 2 halve)

private theorem halve_eval {i : Nat} (z : m 2 = 0) (o : m 3 = 1)
    (two : m 60 = 2) (arg : m 62 = N) (acc : m 63 = i)
    (reg : Addr H W 63) (bits : i+digits N+2 ≤ W) :
    ∃ t, Eval H W (.loop 62 2 halve) m t (4*digits N+1) ∧
      t 63 = ↑(i+digits N : Nat) ∧ (∀ j, j ≠ 62 → j ≠ 63 → t j = m j) := by
  have r₂ : Addr H W 2 := reg.down (by decide)
  have r₃ : Addr H W 3 := reg.down (by decide)
  have r₆₀ : Addr H W 60 := reg.down (by decide)
  have r₆₂ : Addr H W 62 := reg.down (by decide)
  induction N using Nat.strongRecOn generalizing m i with
  | ind N ih =>
    by_cases zero : N = 0
    · subst N
      exact ⟨m,.done r₆₂ (by omega),acc,fun _ _ _ => rfl⟩
    have pos := Nat.pos_of_ne_zero zero
    have step := digits_step pos
    have small : N/2 < 2^(digits N) := by
      have cap : N < 2^(digits N) := by rw [digits,ite_eq_right zero]; exact Nat.lt_log2_self
      omega
    let s := write m 62 (N/2 : Nat)
    let v := write s 63 (i+1 : Nat)
    have div := Eval.binary .div (m:=m) r₆₂ r₆₂ r₆₀
      (setup_pow_data (Nat.le_of_lt small) (by omega))
      (by rw [Bin.apply,arg,two,Int.natCast_ediv]; rfl)
    have add := Eval.binary .add (m:=s) reg reg r₃ (setup_nat_data (N:=i+1) (by omega))
      (by simp [Bin.apply,s,write,acc,o])
    have vz : v 2 = 0 := by simp [v,s,write,z]
    obtain ⟨t,loop,out,save⟩ := ih (N/2) (by omega) (i:=i+1) vz
      (by simp [v,s,write,o]) (by simp [v,s,write,two]) (by simp [v,s,write])
      (write_same ..) (by omega)
    refine ⟨t,?_,?_,?_⟩
    · rw [show 4*digits N+1 = 1+2+1+(4*digits (N/2)+1) by omega]
      exact .again r₆₂ (by omega) (div.seq add) r₂ (Int.le_of_eq vz) loop
    · rw [out,show i+1+digits (N/2) = i+digits N by omega]
    · intro j a b
      rw [save j a b]
      simp [v,s,write,a,b]

theorem log_eval (z : m 2 = 0) (o : m 3 = 1) (two : m 60 = 2) (arg : m 62 = N)
    (pos : 0 < N) (reg : Addr H W 63) (bits : N.log2+3 ≤ W) :
    ∃ t, Eval H W logCmd m t (4*(N.log2+1)+2) ∧ t 63 = ↑(N.log2+1 : Nat) ∧
      (∀ j, j ≠ 62 → j ≠ 63 → t j = m j) := by
  let s := write m 63 0
  have init : Eval H W (.op (.literal 63 0)) m s 1 :=
    .op (.literal reg (reg.down (j:=0) (by decide)).data)
  have count : digits N = N.log2+1 := ite_eq_right (Nat.ne_of_gt pos)
  obtain ⟨t,loop,out,save⟩ := halve_eval (m:=s) (N:=N) (i:=0)
    (by simp [s,write,z]) (by simp [s,write,o]) (by simp [s,write,two])
    (by simp [s,write,arg]) (write_same ..) reg (by omega)
  rw [count,Nat.zero_add] at out
  rw [show 4*(N.log2+1)+2 = 1+(4*digits N+1) by omega]
  exact ⟨_,init.seq loop,out,fun j a b => (save j a b).trans (write_other b _ _)⟩

end MSSC.RAM.Flow.Exact
