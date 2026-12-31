import MSSC.FlowScalePass

/-!
Cost of a direct walk through ternary words. A fixed cutoff B permits
the walk on every dimension up to B. Beyond this range its use needs
a separate bound on 3^n at the supplied exponent.
-/
namespace MSSC.RAM.Flow.Walk

def walkBound (n : Nat) := 8*n+54+15*2^n + 3^n*(15*n+33)

private theorem room {P : Nat} (two : 2 ≤ P) (e a : Nat) :
    256 * (P * (P^e * 2^a)) ≤ P^(e+12) * 2^a := by
  have pad : 256 ≤ P^11 :=
    Nat.le_trans (by decide : 256 ≤ 2^11) (Nat.pow_le_pow_left two _)
  refine Nat.le_trans (Nat.mul_le_mul_right _ pad) (Nat.le_of_eq ?_)
  rw [Nat.pow_add,Nat.pow_succ P 11]
  ac_rfl

private theorem work_base {P d a : Nat} (two : 2 ≤ P) (B : Nat) :
    P^d*2^a ≤ P^(d+2*B)*2^a :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))

private theorem input_base {P n a : Nat} (two : 2 ≤ P) (e : Nat) (rate : n ≤ a) :
    2^n ≤ P^e*2^a :=
  Nat.le_trans (Nat.pow_le_pow_right (by decide) rate)
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))

theorem walk_allowance (n β d B : Nat) {a : Nat} (rate : n ≤ a)
    (small : n ≤ B ∨ 3^n ≤ (n+β+2)^d * 2^a) :
    walkBound n + 4 ≤ (n+β+2)^(d+2*B+12) * 2^a := by
  let P := n+β+2
  let R := P^(d+2*B)*2^a
  have two : 2 ≤ P := by unfold P; omega
  have inputs : 2^n ≤ R := input_base two _ rate
  have words : 3^n ≤ R := by
    rcases small with short | budget
    · calc
        _ ≤ (P^2)^n := Nat.pow_le_pow_left
          (Nat.le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_left two _)) _
        _ ≤ P^(d+2*B) := by
          rw [←Nat.pow_mul]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ R := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    · exact Nat.le_trans budget (work_base two B)
  have per : 15*n+33 ≤ 33*P := by unfold P; omega
  have total := Nat.mul_le_mul words per
  rw [Nat.mul_comm R,Nat.mul_assoc] at total
  have pos : 0 < R := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) inputs
  have count : R ≤ P*R := Nat.le_mul_of_pos_left _ (by omega)
  have size : n+2 ≤ P*R := Nat.le_trans (by unfold P; omega : n+2 ≤ P)
    (Nat.le_mul_of_pos_right _ pos)
  apply Nat.le_trans _ (room two (d+2*B) a)
  change walkBound n + 4 ≤ 256*(P*R)
  unfold walkBound
  omega

theorem other_allowance (n β d B : Nat) {a : Nat} (rate : n ≤ a) :
    max (256*2^n) ((n+β+2)^d*2^a+5) ≤ (n+β+2)^(d+2*B+12)*2^a := by
  let P := n+β+2
  let R := P^(d+2*B)*2^a
  have two : 2 ≤ P := by unfold P; omega
  have inputs : 2^n ≤ R := input_base two _ rate
  have work : P^d*2^a ≤ R := work_base two B
  have count : R ≤ P*R := Nat.le_mul_of_pos_left _ (by omega)
  have pos := Nat.two_pow_pos n
  apply Nat.le_trans _ (room two (d+2*B) a)
  change max (256*2^n) (P^d*2^a+5) ≤ 256*(P*R)
  omega

theorem bits_allowance (n β w B : Nat) :
    max (2*n+4*β+14+B) ((n+β+2)^w) ≤ (n+β+2)^(w+B+5) := by
  let P := n+β+2
  have two : 2 ≤ P := by unfold P; omega
  apply Nat.max_le.mpr
  refine ⟨?_,Nat.pow_le_pow_right (by omega) (by omega)⟩
  have big : B+1 ≤ P^(w+B) := Nat.le_trans Nat.lt_two_pow_self
    (Nat.le_trans (Nat.pow_le_pow_left two B) (Nat.pow_le_pow_right (by omega) (by omega)))
  have pad : 16 ≤ P^4 := Nat.pow_le_pow_left two 4
  have room₁ : P ≤ P*P^(w+B) := Nat.le_mul_of_pos_right _ (by omega)
  have room₂ : P^(w+B) ≤ P*P^(w+B) := Nat.le_mul_of_pos_left _ (by omega)
  calc
    _ ≤ 16*(P*P^(w+B)) := by unfold P at *; omega
    _ ≤ P^4*(P*P^(w+B)) := Nat.mul_le_mul_right _ pad
    _ = P^(w+B+5) := by rw [Nat.pow_add P (w+B),Nat.pow_succ P 4]; ac_rfl

end MSSC.RAM.Flow.Walk
