import MSSC.SliceState

/-! Two fixed buffers suffice for all rectangular passes. Each buffer
reserves a second copy of its capacity for cursor motion, including the
increment after the final output row. -/
namespace MSSC.RAM.Flow.SliceK

variable {H W s d R C p q n : Nat}

structure Buffers (H W s d R : Nat) : Prop where
  src : 64 ≤ s
  dst : 64 ≤ d
  last : Addr H W (s+2*R)
  far : Addr H W (d+2*R)
  sep : s+2*R ≤ d ∨ d+2*R ≤ s

theorem Buffers.flip (h : Buffers H W s d R) : Buffers H W d s R :=
  ⟨h.dst, h.src, h.far, h.last, h.sep.symm⟩

theorem input_cap (cap : C*(max p q)^n ≤ R) : C*p^n ≤ R :=
  Nat.le_trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.le_max_left p q) n)) cap

theorem output_cap (cap : C*(max p q)^n ≤ R) : C*q^n ≤ R :=
  Nat.le_trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.le_max_right p q) n)) cap

theorem capacity_step (cap : C*(max p q)^(n+1) ≤ R) : (q*C)*(max p q)^n ≤ R := by
  rw [Nat.pow_succ', Nat.mul_left_comm C, ← Nat.mul_assoc] at cap
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right C (Nat.le_max_right p q))) cap

private theorem input_slice (cap : C*(max p q)^(n+1) ≤ R) : p*(C*p^n) ≤ R := by
  rw [Nat.mul_left_comm, ← Nat.pow_succ']
  exact input_cap cap

private theorem stride_cap (cap : C*(max p q)^(n+1) ≤ R) (hp : 0 < p) : C*p^n ≤ R :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ hp) (input_slice cap)

theorem Buffers.room (h : Buffers H W s d R) (hp : 0 < p) (cap : C*(max p q)^(n+1) ≤ R) :
    Room H W s d (C*p^n) p q := by
  have src := input_slice cap
  have stride := stride_cap cap hp
  have dst : q*(C*p^n) ≤ R := by
    rw [← Nat.mul_assoc]
    exact input_cap (capacity_step cap)
  have cursor : (q+1)*(C*p^n) ≤ 2*R := by rw [Nat.succ_mul]; omega
  have sep := h.sep
  exact ⟨h.src, h.dst, h.last.down (by omega), h.far.down (by omega), by omega⟩

def powerCost (p q : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | n+1, C => (C*p^n)*(q*(6*p+3)+6)+13+powerCost p q n (q*C)

theorem powerCost_le (cap : C*(max p q)^n ≤ R) (hp : 0 < p) :
    powerCost p q n C ≤ n*(R*(q*(6*p+3)+6)+13)+1 := by
  induction n generalizing C with
  | zero => simp [powerCost]
  | succ n ih =>
    have tail := ih (capacity_step cap)
    have head := Nat.mul_le_mul_right (q*(6*p+3)+6) (stride_cap cap hp)
    rw [powerCost, Nat.succ_mul n]
    omega

end MSSC.RAM.Flow.SliceK
