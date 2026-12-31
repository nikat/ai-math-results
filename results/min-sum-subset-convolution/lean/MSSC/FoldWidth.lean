import MSSC.FoldKernel

/-! Explicit polynomial word allowance for the cyclic RAM kernel. -/
namespace MSSC.RAM.Flow.FoldK
open MSSC.Cyclic MSSC.Kron SliceK

variable {r d Q a b c e H W R k w : Nat} {m t : Mem} {f g : Fin Q → Int}

variable {n β u h j : Nat}

def boundK (n β j u : Nat) := (j+1)*(n+β+2)+u+1

theorem bounds (he : e ≤ n) (limit : Q ≤ (n+β+2)^j * 2^e) :
    size (2^u) ≤ 2^boundK n β j u ∧ Q ≤ 2^boundK n β j u := by
  have two := Nat.two_pow_pos u
  constructor
  · apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide)
      (show u+1 ≤ boundK n β j u by unfold boundK; omega))
    rw [Nat.pow_succ]
    unfold size degree
    omega
  · apply Nat.le_trans limit
    have le := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n:=n+β+2))) j
    apply Nat.le_trans (Nat.mul_le_mul_right _ le)
    rw [←Nat.pow_mul,←Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold boundK
    rw [Nat.succ_mul j,Nat.mul_comm (n+β+2) j]
    omega

private theorem width_estimate (pos : 0 < Q) (fits : Q ≤ 2^k) :
    kernelWidth u Q k w ≤ 200*(Cyclic.widthConstant (2^u)+1)*((k+2)*(k+2)) + 2*w := by
  let d := depth u Q
  let C := Cyclic.widthConstant (2^u)
  have upper : d ≤ k+1 := by
    have log := (Nat.log2_lt (Nat.ne_of_gt pos)).mpr
      (show Q < 2^(k+1) by rw [Nat.pow_succ]; omega)
    exact Nat.succ_le_succ (Nat.le_trans (Nat.div_le_self _ _) (Nat.le_of_lt_succ log))
  let D := (k+2)*(k+2)
  have init := Nat.mul_le_mul (show k+1 ≤ k+2 by omega) (show k+1 ≤ k+2 by omega)
  have index := Nat.mul_le_mul (show k ≤ k+2 by omega) (show d+1 ≤ k+2 by omega)
  have basic : k+2 ≤ D := Nat.le_mul_of_pos_right _ (by omega)
  have pow : C*d ≤ C*D := Nat.mul_le_mul_left _ (by omega)
  have le : C ≤ C*D := Nat.le_mul_of_pos_right _ (by omega)
  unfold kernelWidth productWidth exponent
  rw [Nat.mul_assoc 10,Nat.mul_assoc 4,Nat.mul_assoc 7,Nat.mul_assoc 200,Nat.succ_mul _ ((k+2)*(k+2))]
  change max _ (max _ (7*(C*d)+2*w+C+d+4)) ≤ 200*(C*D+D)+2*w
  apply Nat.max_le.mpr
  refine ⟨by unfold D at *; omega,Nat.max_le.mpr ⟨?_,?_⟩⟩
  · unfold d D at *
    omega
  · omega


def widthDegree (j u h : Nat) := 2*(j+u+5)+Cyclic.widthConstant (2^u)+h+10

theorem kernel_width (pos : 0 < Q) (fits : Q ≤ 2^boundK n β j u)
    (src : w ≤ (n+β+2)^h) :
    kernelWidth u Q (boundK n β j u) w ≤ (n+β+2)^widthDegree j u h := by
  let P := n+β+2
  let C := Cyclic.widthConstant (2^u)
  let k := boundK n β j u
  have two : 2 ≤ P := by unfold P; omega
  have small (v : Nat) : v+1 ≤ P^v :=
    Nat.le_trans Nat.lt_two_pow_self (Nat.pow_le_pow_left two v)
  have high : k+2 ≤ P^(j+u+5) := by
    have step : (j+u+4)*P ≤ P^(j+u+5) := by
      rw [Nat.pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.le_of_succ_le (small _))
    refine Nat.le_trans ?_ step
    change (j+1)*P+u+1+2 ≤ _
    rw [show j+u+4 = j+1+(u+3) by omega,Nat.add_mul (j+1) (u+3)]
    have := Nat.le_mul_of_pos_right (u+3) (by omega : 0 < P)
    omega
  let M := P^(2*(j+u+5)+C+h)
  have core : (C+1)*((k+2)*(k+2)) ≤ M := by
    have a := Nat.mul_le_mul (small C) (Nat.mul_le_mul high high)
    rw [←Nat.pow_add,←Nat.pow_add] at a
    exact Nat.le_trans a (Nat.pow_le_pow_right (by omega) (by omega))
  have v : w ≤ M := Nat.le_trans src (Nat.pow_le_pow_right (by omega) (by omega))
  have pad : 202 ≤ P^10 :=
    Nat.le_trans (by decide : 202 ≤ 2^10) (Nat.pow_le_pow_left two _)
  refine Nat.le_trans (width_estimate pos fits) ?_
  change 200*(C+1)*((k+2)*(k+2))+2*w ≤ P^(2*(j+u+5)+C+h+10)
  rw [Nat.pow_add _ _ 10,Nat.mul_comm _ (P^10),Nat.mul_assoc 200]
  exact Nat.le_trans (by omega : _ ≤ 202*M) (Nat.mul_le_mul_right _ pad)

end MSSC.RAM.Flow.FoldK
