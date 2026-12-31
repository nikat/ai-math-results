import MSSC.WalkRun

/-!
Convert the pass bounds to RAM time and space, including relocation,
refinement and output. The elapsed cost multiplies the instruction
count by the squared word width. Live storage pays the width once.
-/
namespace MSSC.RAM.Flow.Radix

private theorem run_steps (n β T : Nat) (time : T+100*(n+β+2) ≤ (n+β+2)^20*2^n) :
    Walk.runBound n β T ≤ (n+β+2)^56*2^n := by
  let P := n+β+2
  let R := P^20*2^n
  have two : 2 ≤ P := by unfold P; omega
  change T+100*P ≤ R at time
  have entries : 2^n ≤ R := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have visits : R ≤ P*R := Nat.le_mul_of_pos_left _ (by omega)
  have inner : Scale.routeBound n β + T + Refine.stepWork n ≤ 128*R := by
    unfold Scale.routeBound Refine.stepWork
    unfold P at time
    omega
  have passes := Nat.mul_le_mul (show β ≤ P by unfold P; omega) inner
  rw [Nat.mul_left_comm P 128] at passes
  have pad : 8192 ≤ P^35 :=
    Nat.le_trans (by decide : 8192 ≤ 2^35) (Nat.pow_le_pow_left two _)
  calc
    _ ≤ 8192*(P*R) := by
      rw [Walk.runBound,tailSteps_eq]
      unfold Copy.inputBound
      unfold Scale.routeBound Refine.stepWork at *
      unfold P at time
      omega
    _ ≤ P^35*(P*R) := Nat.mul_le_mul_right _ pad
    _ = P^56*2^n := by
      unfold R
      rw [←Nat.mul_assoc P,←Nat.pow_succ',←Nat.mul_assoc,←Nat.pow_add]

theorem run_rates (n β T W : Nat)
    (time : T+100*(n+β+2) ≤ (n+β+2)^20*2^n)
    (width : W ≤ (n+β+2)^12*2^β) :
    Walk.runBound n β T * (max (n+4*β+14) W)^2 ≤ (n+β+2)^80 * 2^(n+2*β) ∧
    256*2^n*max (n+4*β+14) W ≤ (n+β+2)^80 * 2^(n+β) := by
  let P := n+β+2
  have two : 2 ≤ P := by unfold P; omega
  have init : n+4*β+14 ≤ P^12 := (Nat.max_le.mp (Copy.input_words n β 8)).1
  have words : max (n+4*β+14) W ≤ P^12*2^β :=
    Nat.max_le.mpr ⟨Nat.le_trans init (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)),width⟩
  constructor
  · refine Nat.le_trans (Nat.mul_le_mul (run_steps n β T time) (Nat.pow_le_pow_left words 2))
      (Nat.le_of_eq ?_)
    change P^56*2^n*(P^12*2^β)^2 = P^80 * 2^(n+2*β)
    rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.pow_add P 56 24,
      Nat.pow_add 2 n (2*β),Nat.mul_comm β 2]
    exact Nat.mul_mul_mul_comm _ _ _ _
  · have high : 256 ≤ P^68 :=
      Nat.le_trans (by decide : 256 ≤ 2^68) (Nat.pow_le_pow_left two _)
    refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ high) words) (Nat.le_of_eq ?_)
    change P^68*2^n*(P^12*2^β) = P^80*2^(n+β)
    rw [Nat.pow_add P 68 12,Nat.pow_add 2 n β]
    exact Nat.mul_mul_mul_comm _ _ _ _

theorem small_rates (n β T W : Nat)
    (time : T+100*(n+β+2) ≤ (n+β+2)^20*2^n)
    (width : W ≤ (n+β+2)^12*2^β)
    (small : 1000000*β ≤ 242257*n) :
    Walk.runBound n β T * (max (n+4*β+14) W)^2 ≤
      (n+β+2)^80 * 2^(1484514*n/1000000) ∧
    256*2^n*max (n+4*β+14) W ≤ (n+β+2)^80 * 2^(1371800*n/1000000) := by
  obtain ⟨elapsed,space⟩ := run_rates n β T W time width
  exact ⟨Nat.le_trans elapsed
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))),
    Nat.le_trans space
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))⟩

end MSSC.RAM.Flow.Radix
