import MSSC.RadixProduct

/-! Binary powering bounds the instruction count independently of the
packed word length. The width bound retains a factor of 2^β. -/
namespace MSSC.RAM.Flow.Radix

def passCost (n k : Nat) :=
  16*n+4*k+116+Butterfly.cost n+2^n*(144*n+48*k+457)

def words (n k : Nat) := 3*n+2*payload n k+14

theorem budget_mono (n : Nat) {k β : Nat} (hk : k ≤ β) :
    passCost n k ≤ passCost n β ∧ words n k ≤ words n β := by
  have le : payload n k ≤ payload n β := by
    unfold payload stride
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have work := Nat.mul_le_mul_left (2^n)
    (show 144*n+48*k+457 ≤ 144*n+48*β+457 by omega)
  unfold passCost words
  omega

theorem pass_time (n β : Nat) :
    passCost n β + 100*(n+β+2) ≤ (n+β+2)^20*2^n := by
  let u := n+β+2
  have lo : 2 ≤ u := by unfold u; omega
  have spare : 2^19*u ≤ u^20 := by
    rw [Nat.pow_succ u 19]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left lo 19)
  have times : u ≤ u*2^n := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos n)
  have entries : 2^n ≤ u*2^n := Nat.le_mul_of_pos_left _ (by omega)
  have levels : n*2^n ≤ u*2^n := Nat.mul_le_mul_right _ (by unfold u; omega)
  have kernel := Butterfly.cost_eq n
  rw [Nat.mul_assoc 27] at kernel
  have scan := Nat.mul_le_mul_right (2^n)
    (show 144*n+48*β+457 ≤ 649*u by unfold u; omega)
  rw [Nat.mul_comm _ (2^n),Nat.mul_assoc 649] at scan
  apply Nat.le_trans _ (Nat.mul_le_mul_right (2^n) spare)
  rw [Nat.mul_assoc (2^19)]
  unfold passCost
  omega

private theorem payload_bound (n β : Nat) :
    payload n β ≤ (n+β+2)^5*2^β := by
  let u := n+β+2
  have lo : 2 ≤ u := by unfold u; omega
  have width : stride β ≤ u^2*2^β := by
    rw [stride,Nat.pow_add,Nat.mul_comm (2^β)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left lo 2)
  have scale : 2*n+1 ≤ u^2 := by
    rw [Nat.pow_two]
    exact Nat.le_trans (show 2*n+1 ≤ 2*u by unfold u; omega) (Nat.mul_le_mul_right u lo)
  have rows : (n+1)*stride β ≤ u^3*2^β := by
    rw [Nat.pow_succ u 2,Nat.mul_comm (u^2),Nat.mul_assoc]
    exact Nat.mul_le_mul (by unfold u; omega) width
  change payload n β ≤ u^5*2^β
  rw [Nat.pow_add u 2 3,Nat.mul_assoc]
  exact Nat.mul_le_mul scale rows

theorem word_cap (n β : Nat) : words n β ≤ (n+β+2)^12 * 2^β := by
  let u := n+β+2
  have lo : 2 ≤ u := by unfold u; omega
  have spare : 2^7*u^5 ≤ u^12 := by
    rw [Nat.pow_add u 7 5]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left lo 7)
  have basic : u ≤ u^5*2^β :=
    Nat.le_trans (Nat.le_self_pow (by decide) u) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos β))
  have size : payload n β ≤ u^5*2^β := payload_bound n β
  apply Nat.le_trans _ (Nat.mul_le_mul_right (2^β) spare)
  rw [Nat.mul_assoc]
  unfold words
  omega

theorem allowance (n β D : Nat) (limited : 2^β ≤ (n+β+2)^D) :
    passCost n β + 100*(n+β+2) ≤ (n+β+2)^(D+20)*2^n ∧
      words n β ≤ (n+β+2)^(D+12) := by
  constructor
  · exact Nat.le_trans (pass_time n β) (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by omega) (by omega)))
  · rw [Nat.pow_add,Nat.mul_comm]
    exact Nat.le_trans (word_cap n β) (Nat.mul_le_mul_left _ limited)

end MSSC.RAM.Flow.Radix
