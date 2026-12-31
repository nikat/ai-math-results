import MSSC.FlowBase

/-!
A stage doubles the size of each transformed block while halving
the number of block pairs. The empty schedule takes one final test.
The closed form is doubled to keep every coefficient integral.
-/
namespace MSSC.RAM.Flow.Butterfly

def steps : Nat → Nat → Nat
  | 0, _ => 1
  | r+1, d => (8 + 2^r * (9*2^d + 7)) + steps r (d+1)

theorem steps_eq (r d : Nat) :
    2 * steps r d + 12 = 16*r + 9*r*2^(r+d) + 14*2^r := by
  induction r generalizing d with
  | zero => simp [steps]
  | succ r ih =>
    have prev := ih (d+1)
    have expand : 2^r * (9*2^d + 7) = 9*2^(r+d) + 7*2^r := by
      rw [Nat.mul_add,Nat.pow_add,Nat.mul_left_comm (2^r),Nat.mul_comm (2^r) 7]
    have grow : 9*(r+1)*2^(r+1+d) = 9*r*2^(r+(d+1)) + 18*2^(r+d) := by
      rw [show r+1+d = r+(d+1) by omega,Nat.mul_succ 9,Nat.add_mul,
        ←Nat.add_assoc r d 1,Nat.pow_succ]
      omega
    rw [steps,expand,grow,Nat.pow_succ 2 r]
    omega

theorem steps_bound (n : Nat) : steps n 0 ≤ (5*n+15)*2^n := by
  have eq := steps_eq n 0
  have width : n < 2^n := Nat.lt_two_pow_self
  rw [Nat.add_mul,Nat.mul_assoc]
  change 2 * steps n 0 + 12 = 16*n + 9*n*2^n + 14*2^n at eq
  rw [Nat.mul_assoc 9] at eq
  omega

end MSSC.RAM.Flow.Butterfly
