import MSSC.RadixSigned

/-! Width and bit cost of the packed branch, including the five
arithmetic instructions and the conditional jump on each pass. -/
namespace MSSC.RAM.Flow.Hybrid

def smallWidth (n β : Nat) := max (n+4*β+14) (max (n+β+30) (Radix.words n β))

private theorem six_steps (n β T : Nat) :
    Walk.runBound n β (T+6) ≤ 2*Walk.runBound n β T := by
  have eq : Scale.routeBound n β + (T+6) + Refine.stepWork n =
      (Scale.routeBound n β + T + Refine.stepWork n) + 6 := by omega
  unfold Walk.runBound Copy.inputBound
  rw [eq, Nat.mul_add β _ 6]
  omega

theorem small_rates (n β : Nat) (small : 1000000*β ≤ 242257*n) :
    Walk.runBound n β (Radix.passCost n β+6) * (smallWidth n β)^2 ≤
      (n+β+2)^81 * 2^(1484514*n/1000000) ∧
    256*2^n * smallWidth n β ≤ (n+β+2)^81 * 2^(1371800*n/1000000) := by
  let P := n+β+2
  have two : 2 ≤ P := by unfold P; omega
  have head : n+β+30 ≤ P^12 := by
    rw [Nat.pow_succ P 11]
    have scale := Nat.mul_le_mul_right P
      (Nat.le_trans (by decide : 15 ≤ 2^11) (Nat.pow_le_pow_left two 11))
    unfold P at *
    omega
  have words : max (n+β+30) (Radix.words n β) ≤ P^12*2^β :=
    Nat.max_le.mpr ⟨Nat.le_trans head (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)),
      Radix.word_cap n β⟩
  obtain ⟨time,mem⟩ := Radix.small_rates n β _ _ (Radix.pass_time n β) words small
  constructor
  · refine Nat.le_trans (Nat.mul_le_mul_right _ (six_steps n β _)) ?_
    rw [Nat.mul_assoc, Nat.pow_succ _ 80, Nat.mul_comm _ (n+β+2), Nat.mul_assoc (n+β+2)]
    exact Nat.mul_le_mul two time
  · exact Nat.le_trans mem (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by omega) (by decide)))

end MSSC.RAM.Flow.Hybrid
