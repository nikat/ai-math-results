import MSSC.FlowInputCore

/-!
A refinement performs one initial sweep, β counting and update passes,
then a final counting pass. Space and word width are shared by all
passes. Only the time allowance accumulates the pass costs.
-/
namespace MSSC.RAM.Flow.Refine

def stepWork (n : Nat) := 4*n + 30 + 15*2^n

theorem iteration_allowance (n β d : Nat) {a : Nat} (rate : n ≤ a) :
    stepWork n + (β * ((n+β+2)^d * 2^a + stepWork n) + 1 + (n+β+2)^d * 2^a) ≤
      (n+β+2)^(d+15)*2^a := by
  let P := n+β+2
  let R := P^(d+13)*2^a
  have two : 2 ≤ P := by unfold P; omega
  obtain ⟨room,time⟩ := Nat.max_le.mp (Copy.input_allowance n β d rate).2
  have pos : 1 ≤ R := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.two_pow_pos _)
  have sweep : stepWork n ≤ R := by
    apply Nat.le_trans _ room
    have growth : n < 2^n := Nat.lt_two_pow_self
    unfold stepWork
    omega
  have passes := Nat.mul_le_mul_left β (Nat.add_le_add time sweep)
  rw [Nat.mul_add β _ R] at passes
  have scale : 2*(β+2) ≤ P^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul two (by unfold P; omega)
  calc
    _ ≤ 2*(β+2)*R := by
      rw [Nat.mul_assoc 2,Nat.add_mul]
      unfold R P at *
      omega
    _ ≤ P^2*R := Nat.mul_le_mul_right _ scale
    _ = P^(d+15)*2^a := by
      rw [show d+15 = d+13+2 by omega,Nat.pow_add P (d+13)]
      unfold R
      ac_rfl

theorem high_allowance (n β d : Nat) {a : Nat} (rate : n ≤ a) :
    max (256*2^n) ((n+β+2)^d * 2^a) ≤ (n+β+2)^(d+15)*2^a :=
  Nat.le_trans (Copy.input_allowance n β d rate).2
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))

theorem width_allowance (n β w : Nat) :
    max (n+4*β+14) ((n+β+2)^w) ≤ (n+β+2)^(w+4) :=
  Copy.input_words n β w

end MSSC.RAM.Flow.Refine
