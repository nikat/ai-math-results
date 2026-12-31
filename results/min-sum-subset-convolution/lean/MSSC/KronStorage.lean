import MSSC.Kronecker

/-!
Numerical accounts for applying a rectangular Kronecker power. The work
unit is one scalar addition or multiplication. Storage counts scalar
array entries. It excludes the fixed matrix, indices and control stack.
The last-coordinate slices are views of the original input.
-/
namespace MSSC.Kron

/-- Each of p recursive calls produces q^n scalars. For each of the
q^(n+1) final entries, accumulate p products starting at zero. -/
def work (p q : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => p * work p q n + 2*p*q^(n+1)

variable {p q H : Nat}

theorem work_bound (hp : p ≤ H) (hq : q ≤ H) (n : Nat) :
    work p q n ≤ 2*n*p*H^n := by
  induction n with
  | zero => simp [work]
  | succ n ih =>
    rw [work]
    calc
      _ ≤ H * (2*n*p*H^n) + 2*p*H^(n+1) :=
        Nat.add_le_add (Nat.mul_le_mul hp ih) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _))
      _ = 2*n*p*H^(n+1) + 2*p*H^(n+1) := by rw [Nat.pow_succ]; ac_rfl
      _ = 2*(n+1)*p*H^(n+1) := by rw [Nat.mul_succ,Nat.add_mul,Nat.add_mul]

/-- Reserve one output slice per child. A single nested workspace serves
all p children in sequence. Once they finish, the parent combines their
retained slices directly into its own output. -/
def scratch (p q : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => p*q^n + scratch p q n

/-- Input and output arrays are reserved for the entire call. -/
def peak (p q n : Nat) := p^n + q^n + scratch p q n

/-- The slice array, including the current child's output, and its
recursive scratch fit together. The child reads its input in place. -/
theorem scratch_child {i : Nat} (hi : i < p) (q n : Nat) :
    i*q^n + q^n + scratch p q n ≤ scratch p q (n+1) := by
  rw [scratch,←Nat.succ_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _

theorem peak_combine (p q n : Nat) :
    p^(n+1) + p*q^n + q^(n+1) ≤ peak p q (n+1) := by
  rw [peak,scratch]
  omega

theorem scratch_bound (hp : p ≤ H) (hq : q ≤ H) (n : Nat) :
    scratch p q n ≤ n * H^n := by
  induction n with
  | zero => simp [scratch]
  | succ n ih =>
    rw [scratch,Nat.succ_mul]
    by_cases h : H = 0
    · subst H
      have p0 := Nat.eq_zero_of_le_zero hp
      have q0 := Nat.eq_zero_of_le_zero hq
      subst p q
      cases n <;> simp [scratch] at ih ⊢ <;> omega
    have cap : p*q^n ≤ H^(n+1) := by
      rw [Nat.pow_succ,Nat.mul_comm (H^n)]
      exact Nat.mul_le_mul hp (Nat.pow_le_pow_left hq _)
    rw [Nat.add_comm]
    exact Nat.add_le_add (Nat.le_trans ih (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (Nat.le_succ _)))) cap

theorem peak_bound (hp : p ≤ H) (hq : q ≤ H) (n : Nat) :
    peak p q n ≤ (n+2)*H^n := by
  rw [peak,Nat.add_mul,Nat.two_mul,Nat.add_comm (n*H^n)]
  exact Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_left hp _)
    (Nat.pow_le_pow_left hq _)) (scratch_bound hp hq _)

/-- With i axes already transformed, the remaining n-i axes have p
values each and the transformed axes have q values each. -/
def axisSize (p q n i : Nat) := p^(n-i)*q^i

theorem axisSize_bound (hp : p ≤ H) (hq : q ≤ H) {n i : Nat} (hi : i ≤ n) :
    axisSize p q n i ≤ H^n := by
  calc
    _ ≤ H^(n-i)*H^i := Nat.mul_le_mul (Nat.pow_le_pow_left hp _) (Nat.pow_le_pow_left hq _)
    _ = H^n := by rw [←Nat.pow_add,Nat.sub_add_cancel hi]

theorem axis_pair_bound (hp : p ≤ H) (hq : q ≤ H) {n i : Nat} (hi : i < n) :
    axisSize p q n i + axisSize p q n (i+1) ≤ 2*H^n := by
  rw [Nat.two_mul]
  exact Nat.add_le_add (axisSize_bound hp hq (Nat.le_of_lt hi)) (axisSize_bound hp hq hi)

private theorem scale_sum (p : Nat) (f : Nat → Nat) (xs : List Nat) :
    (xs.map (fun i => p * f i)).sum = p * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,Nat.mul_add]

/-- Charging the dot products of each new array in turn gives the
same scalar work as the recursive schedule. -/
theorem work_axes (p q n : Nat) :
    work p q n = ((List.range n).map (fun i => 2*p*axisSize p q n (i+1))).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have same : ∀ i ∈ List.range n,
        2*p*axisSize p q (n+1) (i+1) = p * (2*p*axisSize p q n (i+1)) := by
      intro i hi
      have lt := List.mem_range.mp hi
      rw [axisSize,axisSize,show n+1-(i+1) = n-(i+1)+1 by omega,Nat.pow_succ p]
      ac_rfl
    rw [work,ih,List.range_succ,List.map_append,List.sum_append,
      List.map_congr_left same,scale_sum p]
    simp [axisSize]

end MSSC.Kron
