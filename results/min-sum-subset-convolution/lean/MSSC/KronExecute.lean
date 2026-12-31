import MSSC.KronRun
import MSSC.KronExact

/-! Three rectangular transforms and a pointwise product. The count
covers the scalar additions and multiplications in these four stages. -/
namespace MSSC.Kron
variable {p q r s n H : Nat}

def multiply (r n : Nat) (x y : Grid r n) : Grid r n × Nat :=
  fill r n fun a => (read r n x a * read r n y a, 1)

theorem read_multiply (x y : Grid r n) (a : Word r n) :
    read r n (multiply r n x y).1 a = read r n x a * read r n y a :=
  read_fill r n (fun b => (read r n x b * read r n y b, 1)) a

theorem multiply_cost (x y : Grid r n) : (multiply r n x y).2 = r^n := by
  unfold multiply
  rw [fill_cost _ _ _ 1 (fun _ => rfl),Nat.mul_one]

namespace Factor
def execute (F : Factor p q s r) (n : Nat) (x : Grid p n) (y : Grid q n) : Grid s n × Nat :=
  let a := run F.left n x
  let b := run F.right n y
  let c := multiply r n a.1 b.1
  let t := run F.out n c.1
  (t.1,a.2+b.2+c.2+t.2)

theorem execute_contract (F : Factor p q s r) (n : Nat) (x : Grid p n) (y : Grid q n)
    (z : Word s n) :
    read s n (F.execute n x y).1 z = F.contract (read p n x) (read q n y) z := by
  simp only [execute,run_correct,contract]
  apply congrArg (fun f => act F.out f z)
  funext a
  rw [read_multiply,run_correct,run_correct]

theorem execute_correct {F : Factor p q s r} {T : Tensor3 p q s} (ok : F.Exact T)
    (n : Nat) (x : Grid p n) (y : Grid q n) (z : Word s n) :
    read s n (F.execute n x y).1 z = full T (read p n x) (read q n y) z :=
  (F.execute_contract n x y z).trans (contract_correct ok _ _ _)

theorem execute_cost (F : Factor p q s r) (n : Nat) (x : Grid p n) (y : Grid q n) :
    (F.execute n x y).2 = work p r n + work q r n + r^n + work r s n := by
  simp only [execute,run_cost,multiply_cost]

theorem execute_bound (hp : p ≤ H) (hq : q ≤ H) (hs : s ≤ H) (hr : r ≤ H)
    (F : Factor p q s r) (n : Nat) (x : Grid p n) (y : Grid q n) :
    (F.execute n x y).2 ≤ (2*n*(p+q+r)+1)*H^n := by
  rw [execute_cost]
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (work_bound hp hr n) (work_bound hq hr n)) (Nat.pow_le_pow_left hr n))
      (work_bound hr hs n)) ?_
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul]
  omega

/-- Six reserved arrays (two inputs, three rank arrays, and the output).
Recursive workspace is reused between the three calls. -/
def storage (p q s r n : Nat) :=
  p^n + q^n + 3*r^n + s^n + max (scratch p r n) (max (scratch q r n) (scratch r s n))

theorem storage_bound (hp : p ≤ H) (hq : q ≤ H) (hs : s ≤ H) (hr : r ≤ H) (n : Nat) :
    storage p q s r n ≤ (n+6)*H^n := by
  have h1 := Nat.pow_le_pow_left hp n
  have h2 := Nat.pow_le_pow_left hq n
  have h3 := Nat.pow_le_pow_left hs n
  have h4 := Nat.pow_le_pow_left hr n
  have h5 := scratch_bound hp hr n
  have h6 := scratch_bound hq hr n
  have h7 := scratch_bound hr hs n
  rw [storage,Nat.add_mul]
  omega

end Factor
end MSSC.Kron
