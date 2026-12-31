import MSSC.KronSolve
import MSSC.KronIntermediate

/-!
Signed data bounds for all three recursive transforms and their
pointwise product. The constant depends on the fixed factor matrices
and their dimensions. These bounds do not count addresses or indices.
-/
namespace MSSC.Kron
variable {p q s r n w k m : Nat}

namespace Factor

/-- Computable before any input grid is supplied. -/
def widthConstant (F : Factor p q s r) : Nat :=
  max F.coeffBits ((max p (max q (max s r))).log2 + 1)

theorem widthConstant_spec (F : Factor p q s r) :
    let C := F.widthConstant
    p ≤ 2^C ∧ q ≤ 2^C ∧ s ≤ 2^C ∧ r ≤ 2^C ∧
    (∀ i j, (F.left i j).natAbs ≤ 2^C) ∧
    (∀ i j, (F.right i j).natAbs ≤ 2^C) ∧
    (∀ i j, (F.out i j).natAbs ≤ 2^C) := by
  have dims : max p (max q (max s r)) ≤ 2^F.widthConstant :=
    Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
      (Nat.pow_le_pow_right (by decide) (Nat.le_max_right ..))
  have coeff : 2^F.coeffBits ≤ 2^F.widthConstant :=
    Nat.pow_le_pow_right (by decide) (Nat.le_max_left ..)
  obtain ⟨l,t,o⟩ := F.coeffBits_spec
  exact ⟨by omega,by omega,by omega,by omega,
    fun i j => Nat.le_trans (l i j) coeff, fun i j => Nat.le_trans (t i j) coeff,
    fun i j => Nat.le_trans (o i j) coeff⟩

/-- The intermediate rank grid passed to the final transform in execute. -/
def productGrid (F : Factor p q s r) (n : Nat) (x : Grid p n) (y : Grid q n) : Grid r n :=
  (multiply r n (run F.left n x).1 (run F.right n y).1).1

theorem read_productGrid (F : Factor p q s r) (n : Nat) (x : Grid p n) (y : Grid q n)
    (a : Word r n) :
    read r n (F.productGrid n x y) a =
      read r n (run F.left n x).1 a * read r n (run F.right n y).1 a :=
  read_multiply _ _ _

structure SafeExecution (F : Factor p q s r) (w n : Nat) (x : Grid p n) (y : Grid q n) : Prop where
  left : Safe F.left w n x
  right : Safe F.right w n y
  product : ∀ a, (read r n (F.productGrid n x y) a).natAbs ≤ 2^w
  out : Safe F.out w n (F.productGrid n x y)

variable {F : Factor p q s r} {x : Grid p n} {y : Grid q n}

theorem SafeExecution.mono {w' : Nat} (h : F.SafeExecution w n x y) (le : w ≤ w') :
    F.SafeExecution w' n x y :=
  ⟨h.left.mono le, h.right.mono le,
    fun a => Nat.le_trans (h.product a) (Nat.pow_le_pow_right (by decide) le), h.out.mono le⟩

theorem SafeExecution.output (h : F.SafeExecution w n x y) (z : Word s n) :
    (read s n (F.execute n x y).1 z).natAbs ≤ 2^w :=
  h.out.output z

/-- Each input transform adds 2*C*n to the input exponent. The
pointwise products add the two exponents, then the output transform
adds 2*C*n once more. -/
theorem execute_safe (F : Factor p q s r) (n : Nat) (x : Grid p n) (y : Grid q n)
    (w : Nat) (hx : ∀ i, (read p n x i).natAbs ≤ 2^w)
    (hy : ∀ j, (read q n y j).natAbs ≤ 2^w) :
    F.SafeExecution (6*F.widthConstant*n + 2*w) n x y := by
  let C := F.widthConstant
  obtain ⟨hp,hq,_,hr,hl,ht,ho⟩ := F.widthConstant_spec
  have left := run_safe F.left n x C w hp hl hx
  have right := run_safe F.right n y C w hq ht hy
  have product (a : Word r n) :
      (read r n (F.productGrid n x y) a).natAbs ≤ 2^((2*C*n+w)+(2*C*n+w)) := by
    rw [read_productGrid, Int.natAbs_mul, Nat.pow_add]
    exact Nat.mul_le_mul (left.output a) (right.output a)
  have out := run_safe F.out n (F.productGrid n x y) C _ hr ho product
  have eq : 2*C*n + ((2*C*n+w)+(2*C*n+w)) = 6*C*n+2*w := by
    simp only [Nat.mul_assoc]
    omega
  change F.SafeExecution (6*C*n+2*w) n x y
  rw [← eq]
  exact ⟨left.mono (by omega), right.mono (by omega),
    fun a => Nat.le_trans (product a) (Nat.pow_le_pow_right (by decide) (by omega)), out⟩

theorem execute_output_bound (F : Factor p q s r) (n : Nat) (x : Grid p n) (y : Grid q n)
    (w : Nat) (hx : ∀ i, (read p n x i).natAbs ≤ 2^w)
    (hy : ∀ j, (read q n y j).natAbs ≤ 2^w) (z : Word s n) :
    (read s n (F.execute n x y).1 z).natAbs ≤ 2^(6*F.widthConstant*n + 2*w) :=
  (F.execute_safe n x y w hx hy).output z

end Factor

theorem inputGrid_bound (hk : 0 < k) (a : Fin p) (f : Word p m → Int) {B : Nat}
    (hf : ∀ x, (f x).natAbs ≤ B) (u : Word (p^k) (m/k+1)) :
    (read (p^k) (m/k+1) (inputGrid hk a f) u).natAbs ≤ B := by
  rw [inputGrid, grouped, read_columns]
  exact extend_bound _ _ _ hf _

/-- The same fixed coefficient and dimension bound applies to every
input length, including zero and exact multiples of the block size. -/
theorem solve_safe (hk : 0 < k) (A : Plan p q s k) (a : Fin p) (b : Fin q)
    (f : Word p m → Int) (g : Word q m → Int) (w : Nat)
    (hf : ∀ i, (f i).natAbs ≤ 2^w) (hg : ∀ j, (g j).natAbs ≤ 2^w) :
    (factors A).SafeExecution (6*(factors A).widthConstant*(m+1) + 2*w)
      (m/k+1) (inputGrid hk a f) (inputGrid hk b g) := by
  have h := (factors A).execute_safe _ _ _ w
    (inputGrid_bound hk a f hf) (inputGrid_bound hk b g hg)
  exact h.mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ (round_lengths hk m).1) _)

theorem solve_output_bound (hk : 0 < k) (A : Plan p q s k) (a : Fin p) (b : Fin q)
    (c : Fin s) (f : Word p m → Int) (g : Word q m → Int) (w : Nat)
    (hf : ∀ i, (f i).natAbs ≤ 2^w) (hg : ∀ j, (g j).natAbs ≤ 2^w) (z : Word s m) :
    ((solve hk A a b c f g).1 z).natAbs ≤ 2^(6*(factors A).widthConstant*(m+1) + 2*w) :=
  (solve_safe hk A a b f g w hf hg).output (group (pad (round_lengths hk m).2.1 c z))

end MSSC.Kron
