import MSSC.WalkRun

/-!
Charge the full refinement loop and its dispatch overhead. The fixed
parameter D affects both the instruction allowance and the width.
Only the polynomial degrees depend on this parameter.
-/
namespace MSSC.RAM.Flow.Hybrid

private theorem run_steps (n β T d D a : Nat) (ha : n ≤ a)
    (time : T ≤ (n+β+2)^d*2^a) :
    Walk.runBound n β (T+4*n+D+36) ≤ (n+β+2)^(d+D+15)*2^a := by
  let P := n+β+2
  let R := P^(d+D+1)*2^a
  have two : 2 ≤ P := by unfold P; omega
  have grow (j : Nat) (hj : j ≤ d+D+1) : P^j ≤ P^(d+D+1) :=
    Nat.pow_le_pow_right (by omega) hj
  have coeff : P^(d+D+1) ≤ R := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have dim : P ≤ R := Nat.le_trans (by simpa using grow 1 (by omega)) coeff
  have fixed : D ≤ R := by
    have lower : D ≤ 2^D := Nat.le_of_lt Nat.lt_two_pow_self
    exact Nat.le_trans lower (Nat.le_trans (Nat.pow_le_pow_left two D)
      (Nat.le_trans (grow D (by omega)) coeff))
  have items : 2^n ≤ R := Nat.le_trans (Nat.pow_le_pow_right (by decide) ha)
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have pass : T ≤ R := Nat.le_trans time (Nat.mul_le_mul_right _ (grow d (by omega)))
  have visits : R ≤ P*R := Nat.le_mul_of_pos_left _ (by omega)
  have inner : Scale.routeBound n β + (T+4*n+D+36) + Refine.stepWork n ≤ 128*R := by
    unfold Scale.routeBound Refine.stepWork
    unfold P at dim
    omega
  have passes := Nat.mul_le_mul (show β ≤ P by unfold P; omega) inner
  rw [Nat.mul_left_comm P 128] at passes
  have pad : 8192 ≤ P^13 := Nat.pow_le_pow_left two 13
  calc
    _ ≤ 8192*(P*R) := by
      rw [Walk.runBound,tailSteps_eq]
      unfold Copy.inputBound
      unfold Scale.routeBound Refine.stepWork at *
      unfold P at dim
      omega
    _ ≤ P^13*(P*R) := Nat.mul_le_mul_right _ pad
    _ = P^(d+D+15)*2^a := by
      unfold R
      rw [←Nat.mul_assoc P,←Nat.pow_succ',←Nat.mul_assoc,←Nat.pow_add,
        show 13+(d+D+1+1) = d+D+15 by omega]

private theorem word_bound (n β W w D : Nat) (bits : W ≤ (n+β+2)^w) :
    max W (2*n+4*β+30+(n+β+2)^D) ≤ (n+β+2)^(w+D+6) := by
  let P := n+β+2
  have two : 2 ≤ P := by unfold P; omega
  refine Nat.max_le.mpr ⟨Nat.le_trans bits (Nat.pow_le_pow_right (by omega) (by omega)),?_⟩
  have dim : P ≤ P^(w+D+1) := Nat.le_self_pow (by omega) _
  have lim : P^D ≤ P^(w+D+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have pad : 32 ≤ P^5 := Nat.pow_le_pow_left two 5
  calc
    _ ≤ 32*P^(w+D+1) := by unfold P at *; omega
    _ ≤ P^5 * P^(w+D+1) := Nat.mul_le_mul_right _ pad
    _ = P^(w+D+6) := by rw [←Nat.pow_add,show 5+(w+D+1) = w+D+6 by omega]

private theorem space_bound (n β H d b : Nat) (hb : n ≤ b)
    (mem : H ≤ (n+β+2)^d*2^b) :
    max H (256*2^n) ≤ (n+β+2)^(d+8)*2^b := by
  have two : 2 ≤ n+β+2 := by omega
  have pad : 256 ≤ (n+β+2)^(d+8) := Nat.le_trans (Nat.pow_le_pow_left two 8)
    (Nat.pow_le_pow_right (by omega) (by omega))
  exact Nat.max_le.mpr
    ⟨Nat.le_trans mem (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))),
     Nat.mul_le_mul pad (Nat.pow_le_pow_right (by decide) hb)⟩

theorem wide_rates (n β T H W d w D a b : Nat) (ha : n ≤ a) (hb : n ≤ b)
    (time : T ≤ (n+β+2)^d*2^a) (mem : H ≤ (n+β+2)^d*2^b)
    (bits : W ≤ (n+β+2)^w) :
    let U := max W (2*n+4*β+30+(n+β+2)^D)
    Walk.runBound n β (T+4*n+D+36)*U^2 ≤ (n+β+2)^(d+2*w+4*D+100)*2^a ∧
      max H (256*2^n)*U ≤ (n+β+2)^(d+2*w+4*D+100)*2^b := by
  have words := word_bound n β W w D bits
  constructor
  · apply Nat.le_trans (Nat.mul_le_mul (run_steps n β T d D a ha time)
      (Nat.pow_le_pow_left words 2))
    rw [Nat.mul_right_comm,←Nat.pow_mul,←Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
  · apply Nat.le_trans (Nat.mul_le_mul (space_bound n β H d b hb mem) words)
    rw [Nat.mul_right_comm,←Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))

end MSSC.RAM.Flow.Hybrid
