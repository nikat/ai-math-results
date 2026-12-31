import MSSC.KronSolve
import MSSC.KronBuild
import MSSC.KronCount

/-! Materialize one shared output grid for every ordinary transform
position. Repeated input addresses are accumulated before the grid
is padded. Every occurrence then costs one scalar addition. -/
namespace MSSC.Kron
open Mask Suffix
variable {p q s k m n : Nat}
variable {T : Tensor3 p q s} {A : Plan p q s k} {a : Fin p} {b : Fin q} {c : Fin s}

def position (hk : 0 < k) (A : Plan p q s k) (a : Fin p) (b : Fin q) (c : Fin s)
    (xs : Tensor.Inputs (Fin p) m) (ys : Tensor.Inputs (Fin q) m) : (Word s m → Int) × Nat :=
  let x := scatterCounted xs
  let y := scatterCounted ys
  let out := solve hk A a b c (m:=m) (readArray x.1) (readArray y.1)
  (out.1,x.2 + y.2 + out.2)

theorem position_correct (hk : 0 < k) (ok : Tensor.Represents T A) (one : T a b c = 1)
    (xs : Tensor.Inputs (Fin p) m) (ys : Tensor.Inputs (Fin q) m) (z : Word s m) :
    (position hk A a b c xs ys).1 z = Tensor.dense T xs ys z := by
  simp only [position,scatterCounted_value,solve_correct hk ok one]
  exact full_scatter T xs ys z

theorem position_cost (hk : 0 < k) (A : Plan p q s k) (a : Fin p) (b : Fin q) (c : Fin s)
    (xs : Tensor.Inputs (Fin p) m) (ys : Tensor.Inputs (Fin q) m) :
    (position hk A a b c xs ys).2 = xs.length + ys.length + charge p q s k A.length m := by
  simp only [position,scatterCounted_cost,solve_cost]

abbrev Slices (s m n : Nat) := ArrayTree (Word s m → Int) n

def slices (hk : 0 < k) (A : Plan p q s k) (a : Fin p) (b : Fin q) (c : Fin s)
    (u v : Nat) (xs : Columns (Fin p) m n) (ys : Columns (Fin q) m n) : Slices s m n × Nat :=
  let x := forwardCounted u xs
  let y := forwardCounted v ys
  let t := build n fun i => position hk A a b c (project x.1 i) (project y.1 i)
  (t.1,x.2 + y.2 + t.2)

theorem slices_correct (hk : 0 < k) (ok : Tensor.Represents T A) (one : T a b c = 1)
    (u v : Nat) (xs : Columns (Fin p) m n) (ys : Columns (Fin q) m n) (z : Word s m) (i : Addr n) :
    (slices hk A a b c u v xs ys).1.read i z = down (pairAt T u v xs ys z) i := by
  simp only [slices,forwardCounted_value,build_read,position_correct hk ok one,down_pairAt]

theorem slices_cost (hk : 0 < k) (A : Plan p q s k) (a : Fin p) (b : Fin q) (c : Fin s)
    (u v : Nat) (xs : Columns (Fin p) m n) (ys : Columns (Fin q) m n) :
    2 * (slices hk A a b c u v xs ys).2 =
      (xs.length+ys.length)*(n*2^n) +
        2*(2^n*(xs.length+ys.length+charge p q s k A.length m)) := by
  simp only [slices,forwardCounted_value]
  rw [build_cost _ _ (xs.length+ys.length+charge p q s k A.length m),
    Nat.mul_add,Nat.mul_add,forwardCounted_cost,forwardCounted_cost,Nat.add_mul]
  intro i
  simp only [position_cost,project,forward,List.length_map]

end MSSC.Kron
