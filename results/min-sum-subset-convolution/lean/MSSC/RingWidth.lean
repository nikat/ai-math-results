import MSSC.RingRoom

/-! One polynomial word allowance covers the transforms, cyclic
products and transposed copies for all rank words. -/
namespace MSSC.RAM.Flow.RingK
open FoldK

def groupWidth (c n u Q k w : Nat) :=
  max (rowWidth u Q k (2*c*n+w)) (6*c*n+2*k+2*w+c+n+2)

def groupWidthDegree (c j u h : Nat) := widthDegree j u (c+j+u+h+5)

variable {L β j u c n Q w h : Nat}

theorem group_width (power : n ≤ L) (fits : Q ≤ 2^boundK L β j u)
    (pos : 0 < Q) (src : w ≤ (L+β+2)^h) :
    groupWidth c n u Q (boundK L β j u) w ≤ (L+β+2)^groupWidthDegree c j u h := by
  let P := L+β+2
  let D := c+j+u+h+1
  let M := P^D
  have two : 2 ≤ P := by unfold P; omega
  have np : n+2 ≤ P := by unfold P; omega
  have small (v : Nat) : v+1 ≤ P^v :=
    Nat.le_trans Nat.lt_two_pow_self (Nat.pow_le_pow_left two v)
  have le (e : Nat) (he : e ≤ D) : P^e ≤ M :=
    Nat.pow_le_pow_right (by omega) he
  have mul (v : Nat) (hv : v+1 ≤ D) : (v+1)*P ≤ M := by
    apply Nat.le_trans _ (le _ hv)
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right _ (small v)
  have cn : c*n ≤ M :=
    Nat.le_trans (Nat.mul_le_mul (Nat.le_succ c) (by omega)) (mul c (by unfold D; omega))
  have cm := Nat.le_trans (small c) (le c (by unfold D; omega))
  have nm := Nat.le_trans np (show P ≤ M by simpa using le 1 (by unfold D; omega))
  have wm := Nat.le_trans src (le h (by unfold D; omega))
  have km : boundK L β j u ≤ 2*M := by
    have part := mul j (by unfold D; omega)
    have tail := Nat.le_trans (small u) (le u (by unfold D; omega))
    change (j+1)*P+u+1 ≤ _
    omega
  have pad : 16*M ≤ P^(c+j+u+h+5) := by
    change 16*M ≤ P^(D+4)
    rw [Nat.pow_add,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left two 4)
  have input : 2*c*n+w ≤ P^(c+j+u+h+5) := by
    rw [Nat.mul_assoc]
    omega
  have total : 16*M ≤ P^groupWidthDegree c j u h :=
    Nat.le_trans pad (Nat.pow_le_pow_right (by omega) (by unfold groupWidthDegree widthDegree; omega))
  have row := kernel_width pos fits input
  unfold groupWidth rowWidth
  rw [Nat.mul_assoc 2 c,Nat.mul_assoc 6 c]
  refine Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨?_,?_⟩,?_⟩
  · rw [←Nat.mul_assoc 2 c]
    exact row
  · exact Nat.le_trans (by omega) total
  · exact Nat.le_trans (by omega) total

end MSSC.RAM.Flow.RingK
