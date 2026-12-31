import MSSC.SpliceSize

/-! Uniform word and exponent bounds for the tensor capacities of a sheet. -/
namespace MSSC.RAM.Flow.SpliceK
open ArchiveK LetterK ScoreK

variable {n i s r K w W J e : Nat} {L : Spec s r}

def alphabet (L : Spec s r) :=
  max (L.R*2^L.t*L.xs.length) (max L.ys.length (L.R*L.zs.length))

def capBits (L : Spec s r) (K w : Nat) := ((alphabet L).log2+1)*K+w

def capWidth (n : Nat) (L : Spec s r) (K w : Nat) := capBits L K w*(n+1)+n+3

theorem caps (U : Sheet n i K w L) (blocks : U.m ≤ n) (width : capWidth n L K w ≤ W) :
    Data W ↑(U.m/K+1 : Nat) ∧
    Data W ↑(((L.R*2^L.t*L.xs.length)^K*2^w)^(U.m/K+1) : Nat) ∧
    Data W ↑((L.ys.length^K*2^w)^(U.m/K+1) : Nat) ∧
    Data W ↑(((L.R*L.zs.length)^K*2^w)^(U.m/K+1) : Nat) := by
  have count : U.m/K+1 ≤ n+1 := Nat.add_le_add_right (Nat.le_trans (Nat.div_le_self ..) blocks) _
  unfold capWidth at width
  have good (t : Nat) (ht : t ≤ alphabet L) :
      Data W ↑((t^K*2^w)^(U.m/K+1) : Nat) := by
    have base : t^K*2^w ≤ 2^capBits L K w := by
      rw [capBits, Nat.pow_add 2 _ w, Nat.pow_mul 2 _ K]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
        (Nat.le_trans ht (Nat.le_of_lt Nat.lt_log2_self)) _)
    apply ShiftK.fit (p:=capBits L K w * (n+1)) (by omega)
    rw [Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_left base _)
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) count)
  exact ⟨ShiftK.fit (p:=n+1) (by omega) (Nat.le_trans count (Nat.le_of_lt Nat.lt_two_pow_self)),
    good _ (Nat.le_max_left ..),
    good _ (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)),
    good _ (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))⟩

def axisExponent (J : Nat) := (24*J+6).log2+2

theorem axis_linear (U : Sheet n i K w L) (β J : Nat) (small : (U.p.stage i).D.bits ≤ n) :
    n+(U.p.stage i).D.bits+AxisK.digits n β (trialBits n β J) ≤
      (24*J+6)*(n+β+2) := by
  unfold AxisK.digits trialBits
  rw [Nat.add_mul (24*J) 1, Nat.add_mul (24*J) 6]
  omega

theorem axis (U : Sheet n i K w L) (β : Nat) (small : (U.p.stage i).D.bits ≤ n)
    (large : axisExponent J ≤ e) :
    n+(U.p.stage i).D.bits+AxisK.digits n β (trialBits n β J) ≤ (n+β+2)^e := by
  apply Nat.le_trans (axis_linear U β J small)
  have power : 24*J+6 ≤ (n+β+2)^((24*J+6).log2+1) :=
    Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self) (Nat.pow_le_pow_left (by omega : 2 ≤ n+β+2) _)
  apply Nat.le_trans (Nat.mul_le_mul_right (n+β+2) power)
  rw [← Nat.pow_succ]
  exact Nat.pow_le_pow_right (by omega) large

end MSSC.RAM.Flow.SpliceK
