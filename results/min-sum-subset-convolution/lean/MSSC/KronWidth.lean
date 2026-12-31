import MSSC.Kronecker

/-!
Bounds on signed integer values in a Kronecker power. Partial sums
are bounded without relying on cancellation. The width convention
is the one used for RAM data, namely log2 of the magnitude plus two.
-/
namespace MSSC.Kron
open Tensor

private theorem list_bound (xs : List Int) (B : Nat) (h : ∀ z ∈ xs, z.natAbs ≤ B) :
    xs.sum.natAbs ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.le_trans (Int.natAbs_add_le ..)
      (Nat.add_le_add (h x List.mem_cons_self) (ih fun z hz => h z (List.mem_cons_of_mem _ hz)))

/-- Includes every prefix accumulator as well as sparse partial sums. -/
theorem sigma_sublist_bound (p B : Nat) (f : Fin p → Int) (h : ∀ i, (f i).natAbs ≤ B)
    {xs : List Int} (sub : xs.Sublist (List.ofFn f)) : xs.sum.natAbs ≤ p * B := by
  have len := sub.length_le
  rw [List.length_ofFn] at len
  refine Nat.le_trans (list_bound xs B ?_) (Nat.mul_le_mul_right _ len)
  intro z hz
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (sub.subset hz)
  exact h i

theorem sigma_bound (p B : Nat) (f : Fin p → Int) (h : ∀ i, (f i).natAbs ≤ B) :
    (sigma p f).natAbs ≤ p * B :=
  sigma_sublist_bound p B f h (.refl _)

theorem sum_bound (p n B : Nat) (f : Word p n → Int) (h : ∀ x, (f x).natAbs ≤ B) :
    (sum p n f).natAbs ≤ p^n * B := by
  induction n with
  | zero =>
    rw [sum, Nat.pow_zero, Nat.one_mul]
    exact h _
  | succ n ih =>
    rw [sum, Nat.pow_succ', Nat.mul_assoc]
    exact sigma_bound _ _ _ fun a => ih _ (fun x => h (snoc x a))

theorem product_bound (n C : Nat) (f : Fin n → Int) (h : ∀ i, (f i).natAbs ≤ C) :
    (product n f).natAbs ≤ C^n := by
  induction n with
  | zero => simp [product]
  | succ n ih =>
    rw [product, Int.natAbs_mul, Nat.pow_succ]
    exact Nat.mul_le_mul (ih _ fun i => h i.castSucc) (h _)

variable {p q n : Nat}

theorem entry_bound (M : Matrix p q) (C : Nat) (hc : ∀ i j, (M i j).natAbs ≤ C)
    (y : Word q n) (a : Word p n) : (entry M y a).natAbs ≤ C^n :=
  product_bound n C _ fun i => hc (y i) (a i)

theorem act_term_bound (M : Matrix p q) (x : Word p n → Int) (C B : Nat)
    (hc : ∀ i j, (M i j).natAbs ≤ C) (hb : ∀ i, (x i).natAbs ≤ B)
    (y : Word q n) (a : Word p n) : (x a * entry M y a).natAbs ≤ C^n * B := by
  rw [Int.natAbs_mul, Nat.mul_comm]
  exact Nat.mul_le_mul (entry_bound M C hc y a) (hb a)

theorem act_bound (M : Matrix p q) (x : Word p n → Int) (C B : Nat)
    (hc : ∀ i j, (M i j).natAbs ≤ C) (hb : ∀ i, (x i).natAbs ≤ B)
    (y : Word q n) : (act M x y).natAbs ≤ (p*C)^n * B := by
  rw [Nat.mul_pow, Nat.mul_assoc]
  exact sum_bound p n _ _ (act_term_bound M x C B hc hb y)

theorem width_of_pow {v : Int} {m : Nat} (h : v.natAbs ≤ 2^m) :
    v.natAbs.log2 + 2 ≤ m + 2 := by
  apply Nat.add_le_add_right
  by_cases z : v.natAbs = 0
  · simp [z]
  · exact Nat.le_of_lt_succ ((Nat.log2_lt z).mpr
      (Nat.lt_of_le_of_lt h (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))))

theorem sigma_sublist_width (p k w : Nat) (f : Fin p → Int) (hp : p ≤ 2^k)
    (h : ∀ i, (f i).natAbs ≤ 2^w) {xs : List Int} (sub : xs.Sublist (List.ofFn f)) :
    xs.sum.natAbs.log2 + 2 ≤ k + w + 2 := by
  apply width_of_pow
  rw [Nat.pow_add]
  exact Nat.le_trans (sigma_sublist_bound _ _ _ h sub) (Nat.mul_le_mul_right _ hp)

theorem act_pow_bound (M : Matrix p q) (x : Word p n → Int) (k w : Nat)
    (hp : p ≤ 2^k) (hc : ∀ i j, (M i j).natAbs ≤ 2^k) (hb : ∀ i, (x i).natAbs ≤ 2^w)
    (y : Word q n) : (act M x y).natAbs ≤ 2^(2*k*n + w) := by
  rw [Nat.pow_add, Nat.pow_mul, Nat.two_mul, Nat.pow_add]
  exact Nat.le_trans (act_bound M x _ _ hc hb y)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hp) n))

theorem act_width (M : Matrix p q) (x : Word p n → Int) (k w : Nat)
    (hp : p ≤ 2^k) (hc : ∀ i j, (M i j).natAbs ≤ 2^k) (hb : ∀ i, (x i).natAbs ≤ 2^w)
    (y : Word q n) : (act M x y).natAbs.log2 + 2 ≤ 2*k*n + w + 2 :=
  width_of_pow (act_pow_bound M x k w hp hc hb y)

/-- An accumulator anywhere in the recursive sum for act. The function
complete fills the remaining fixed coordinates of the input word.
No injectivity or nonzero alphabet assumption is needed. -/
theorem act_partial_width (M : Matrix p q) (x : Word p n → Int) (k w : Nat)
    (hp : p ≤ 2^k) (hc : ∀ i j, (M i j).natAbs ≤ 2^k) (hb : ∀ i, (x i).natAbs ≤ 2^w)
    (y : Word q n) {d : Nat} (hd : d+1 ≤ n) (complete : Word p (d+1) → Word p n)
    {xs : List Int} (sub : xs.Sublist (List.ofFn fun a : Fin p =>
      sum p d fun z => let u := complete (snoc z a); x u * entry M y u)) :
    xs.sum.natAbs.log2 + 2 ≤ 2*k*n + w + 2 := by
  apply width_of_pow
  have partialSum := sigma_sublist_bound p (p^d * ((2^k)^n * 2^w)) _
    (fun a => sum_bound p d _ _ (fun z =>
      act_term_bound M x _ _ hc hb y (complete (snoc z a)))) sub
  rw [← Nat.mul_assoc, ← Nat.pow_succ'] at partialSum
  have lo := Nat.le_trans (Nat.pow_le_pow_left hp (d+1))
    (Nat.pow_le_pow_right (Nat.pow_pos (by decide : 0 < 2)) hd)
  rw [Nat.pow_add, Nat.pow_mul, Nat.two_mul, Nat.pow_add, Nat.mul_pow, Nat.mul_assoc]
  exact Nat.le_trans partialSum (Nat.mul_le_mul_right _ lo)

end MSSC.Kron
