import MSSC.CyclicWidth

/-! A counted implementation of cyclic convolution. We count the
integer arithmetic in the three matrix transforms, the pointwise
products, each scatter addition, formation of the common divisor by
successive multiplication and one division per result. Table setup
depends only on the radix. Index calculations, memory access and loop
control are outside this scalar count. -/
namespace MSSC.Cyclic
open Kron
variable {r d Q : Nat}

private def power (x : Int) : Nat → Int × Nat
  | 0 => (1,0)
  | n+1 =>
    let a := power x n
    (a.1*x,a.2+1)

private theorem power_eq (x : Int) (n : Nat) : power x n = (x^n,n) := by
  induction n with
  | zero => simp [power]
  | succ n ih => simp [power,ih,Int.pow_succ]

private def tick (pos : 0 < Q) (a : Grid (size r) d)
    (u : Vector Int Q × Nat) (z : Word (size r) d) : Vector Int Q × Nat :=
  (addAt pos a u.1 z,u.2+1)

private theorem tick_eq (pos : 0 < Q) (a : Grid (size r) d) (xs : List (Word (size r) d))
    (u : Vector Int Q × Nat) :
    xs.foldl (tick pos a) u = (xs.foldl (addAt pos a) u.1,u.2+xs.length) := by
  induction xs generalizing u with
  | nil => rfl
  | cons z xs ih =>
    rw [List.foldl_cons,ih,List.foldl_cons,List.length_cons]
    simp only [tick]
    congr 1
    omega

def counted (r d : Nat) (pos : 0 < Q) (f g : Fin Q → Int) : Vector Int Q × Nat :=
  let out := transformed r d f g
  let v := (outputWords r d).foldl (tick pos out.1) (Vector.replicate Q 0,0)
  let den := power (scale (degree r)) d
  let ans := v.1.map (fun z => z / den.1)
  (ans,out.2+v.2+den.2+ans.size)

theorem counted_eq (r d : Nat) (pos : 0 < Q) (f g : Fin Q → Int) :
    counted r d pos f g = (convolve r d pos f g,(transformed r d f g).2+(size r)^d+d+Q) := by
  dsimp only [counted]
  rw [tick_eq,outputWords_length,power_eq]
  simp only [Nat.zero_add]
  rfl

theorem counted_correct (pos : 0 < Q) (h : Q ≤ r^d) (f g : Fin Q → Int) (k : Fin Q) :
    (counted r d pos f g).1[k.val] = convolution f g k := by
  rw [counted_eq]
  exact convolve_correct pos h f g k

theorem size_ge (r : Nat) : r ≤ size r := by unfold size degree; omega

def multiplier (r d : Nat) := 2*d*(r+r+size r)+d+3

theorem counted_cost (pos : 0 < Q) (h : Q ≤ r^d) (f g : Fin Q → Int) :
    (counted r d pos f g).2 ≤ multiplier r d * (size r)^d := by
  have le := size_ge r
  have out := Factor.execute_bound le le (Nat.le_refl _) (Nat.le_refl _)
    (factor r) d (input r d f) (input r d g)
  have q := Nat.le_trans h (Nat.pow_le_pow_left le d)
  have pad := Nat.le_mul_of_pos_right d (Nat.lt_of_lt_of_le pos q)
  rw [counted_eq]
  simp only [transformed,multiplier,Nat.add_mul,Nat.one_mul] at out ⊢
  omega

theorem storage_bound (r d : Nat) :
    Factor.storage r r (size r) (size r) d ≤ (d+6)*(size r)^d :=
  Factor.storage_bound (size_ge r) (size_ge r) (Nat.le_refl _) (Nat.le_refl _) d

/-- Take a bits per input digit. -/
def depth (a Q : Nat) : Nat := Q.log2 / a + 1

theorem depth_fits {a : Nat} (ha : 0 < a) (Q : Nat) : Q ≤ (2^a)^depth a Q := by
  have div := Nat.div_add_mod Q.log2 a
  have mod := Nat.mod_lt Q.log2 ha
  rw [depth,← Nat.pow_mul,Nat.mul_succ]
  exact Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem padded_volume (a : Nat) (pos : 0 < Q) :
    (2^a)^depth a Q ≤ Q*2^a := by
  rw [depth,← Nat.pow_mul,Nat.mul_succ,Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.le_trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _))
    (Nat.log2_self_le (by omega)))

theorem digit_volume (a : Nat) (pos : 0 < Q) :
    (size (2^a))^depth a Q ≤ Q*2^a*2^depth a Q := by
  have le : size (2^a) ≤ 2^a*2 := by
    have := Nat.two_pow_pos a
    unfold size degree
    omega
  refine Nat.le_trans (Nat.pow_le_pow_left le _) ?_
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_right _ (padded_volume a pos)

/-- A deterministic choice of all dimensions from the modulus
and a fixed positive digit width. -/
def solve (a : Nat) (pos : 0 < Q) (f g : Fin Q → Int) : Vector Int Q × Nat :=
  counted (2^a) (depth a Q) pos f g

theorem solve_correct {a : Nat} (ha : 0 < a) (pos : 0 < Q)
    (f g : Fin Q → Int) (k : Fin Q) :
    (solve a pos f g).1[k.val] = convolution f g k :=
  counted_correct pos (depth_fits ha Q) f g k

theorem solve_cost {a : Nat} (ha : 0 < a) (pos : 0 < Q) (f g : Fin Q → Int) :
    (solve a pos f g).2 ≤ multiplier (2^a) (depth a Q) * (Q*2^a*2^depth a Q) :=
  Nat.le_trans (counted_cost pos (depth_fits ha Q) f g)
    (Nat.mul_le_mul_left _ (digit_volume a pos))

end MSSC.Cyclic
