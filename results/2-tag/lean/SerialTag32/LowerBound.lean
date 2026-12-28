import SerialTag32.Counting

/-! A uniform, explicit lower bound on the longest initial word.
All logarithms below are integer base-two logarithms. -/
namespace SerialTag32
namespace Lower
variable {α : Type}

theorem scale (m : Nat) (large : 1024 ≤ m) :
    ∃ k : Nat, 0 < k ∧ 20*2^k ≤ m ∧ m*(m+1).log2 ≤ 192*(k*2^k) := by
  have ten : 10 ≤ m.log2 := (Nat.le_log2 (by omega)).mpr large
  let k := m.log2 - 5
  have e : m.log2 = k+5 := by unfold k;omega
  have bot := Nat.log2_self_le (n := m) (by omega)
  have top := Nat.lt_log2_self (n := m)
  rw [e,Nat.pow_add,Nat.mul_comm] at bot
  rw [e,show k+5+1=k+6 by omega,Nat.pow_add,Nat.mul_comm] at top
  have g : (m+1).log2 ≤ k+6 := by
    apply Nat.le_of_lt_succ
    apply (Nat.log2_lt (by omega)).mpr
    rw [Nat.pow_succ,Nat.pow_add,Nat.mul_comm (2^k)]
    omega
  refine ⟨k,by omega,by omega,?_⟩
  have u : m*(m+1).log2 ≤ (64*2^k)*(3*k) :=
    Nat.mul_le_mul (by omega) (by omega)
  calc
    _ ≤ _ := u
    _ = 64*(3*(k*2^k)) := by
      rw [Nat.mul_assoc,Nat.mul_comm (2^k),Nat.mul_assoc]
    _ = _ := by rw [← Nat.mul_assoc 64 3]

theorem lower_bound (A : List α) (E : Encoder α) (R : List α → Bits → Bits → Prop)
    (det : Functional R) (ok : Correct A E R) (big : 2 ≤ A.length)
    (m n L : Nat) (large : 1024 ≤ m) (short : Bound E m n L) :
    m*(m+1).log2 + n ≤ 384*A.length*L := by
  obtain ⟨k,pos,fits,z⟩ := scale m large
  have b := entropy A E R det ok _ big rfl m n k L pos fits short
  rw [show 384 = 192*2 by decide,Nat.mul_assoc 192 2,Nat.mul_assoc 192]
  omega

/-- A concrete input attaining the bound, for every data length,
including zero. No assumption about the encoder being factored. -/
theorem witness (A : List α) (E : Encoder α) (R : List α → Bits → Bits → Prop)
    (det : Functional R) (ok : Correct A E R) (big : 2 ≤ A.length)
    (m n : Nat) (large : 1024 ≤ m) :
    ∃ i, i+1 ≤ m ∧ ∃ (p : Source.Program (i+1)) (x y : Bits),
      x.length+y.length = n ∧ m*(m+1).log2 + n ≤ 384*A.length*(E i p x y).length := by
  let D := m*(m+1).log2+n
  let c := 384*A.length
  have hc : 0 < c := by unfold c;omega
  have hd : 0 < D := by
    have hi : 10 ≤ (m+1).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
    exact Nat.add_pos_left (Nat.mul_pos (by omega) (by omega)) _
  let L := (D-1)/c
  apply Classical.byContradiction
  intro no
  have a : Bound E m n L := by
    intro i l p x y e
    apply (Nat.le_div_iff_mul_le hc).mpr
    have b : ¬D ≤ c*(E i p x y).length :=
      fun h => no ⟨i,l,p,x,y,e,h⟩
    rw [Nat.mul_comm];omega
  have t : D ≤ c*L := lower_bound A E R det ok big m n L large a
  have g := Nat.mul_div_le (D-1) c
  unfold L at t
  omega

end Lower
end SerialTag32
