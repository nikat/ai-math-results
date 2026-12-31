import MSSC.KronInputs
import MSSC.SuffixBatch

/-!
Scalar operation counters for materializing a dense input and for the
ordinary suffix transforms. Each scatter update adds one coefficient,
including the first occurrence at an index. The counters omit indexing,
allocation, layer tests and the arithmetic on the counters.
-/
namespace MSSC.Kron
open Suffix Mask

variable {p m n : Nat}

def scatterCounted (xs : Tensor.Inputs (Fin p) m) : Array Int × Nat :=
  xs.foldr (fun a t => (t.1.modify (index a.1).val (a.2 + ·), t.2 + 1))
    (Array.replicate (p^m) 0, 0)

theorem scatterCounted_value (xs : Tensor.Inputs (Fin p) m) :
    (scatterCounted xs).1 = scatterArray xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [scatterCounted,scatterArray,List.foldr_cons] at ih ⊢; rw [ih]

theorem scatterCounted_inBounds (xs : Tensor.Inputs (Fin p) m) (x : Word p m) :
    (index x).val < (scatterCounted xs).1.size := by
  rw [scatterCounted_value,scatterArray_size]
  exact (index x).isLt

theorem scatterCounted_cost (xs : Tensor.Inputs (Fin p) m) :
    (scatterCounted xs).2 = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [scatterCounted,List.foldr_cons,List.length_cons] at ih ⊢
    rw [ih]

def forwardCounted (k : Nat) (xs : Columns (Fin p) m n) : Columns (Fin p) m n × Nat :=
  xs.foldr (fun a t =>
    let z := Cube.transformCounted (· + ·) (Cube.init n (layer k a.2.atMask))
    ((a.1,z.1) :: t.1, z.2 + t.2)) ([],0)

theorem forwardCounted_value (k : Nat) (xs : Columns (Fin p) m n) :
    (forwardCounted k xs).1 = forward k xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [forwardCounted,forward,List.foldr_cons,List.map_cons,Cube.zeta,
      Cube.transformCounted_value] at ih ⊢
    rw [ih]

theorem forwardCounted_cost (k : Nat) (xs : Columns (Fin p) m n) :
    2 * (forwardCounted k xs).2 = xs.length * (n * 2^n) := by
  induction xs with
  | nil => simp [forwardCounted]
  | cons a xs ih =>
    simp only [forwardCounted,List.foldr_cons,List.length_cons,Nat.mul_add,
      Cube.transformCounted_cost,Nat.succ_mul xs.length] at ih ⊢
    rw [ih,Nat.add_comm]

def inverseCounted (f : Addr n → Int) : Cube n × Nat :=
  Cube.transformCounted (· - ·) (Cube.init n f)

theorem inverseCounted_value (f : Addr n → Int) :
    (inverseCounted f).1 = (Cube.init n f).mobius :=
  Cube.transformCounted_value _ _

theorem inverseCounted_cost (f : Addr n → Int) :
    2 * (inverseCounted f).2 = n * 2^n :=
  Cube.transformCounted_cost _ _

end MSSC.Kron
