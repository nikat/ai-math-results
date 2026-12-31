import MSSC.KronFactor
import MSSC.KronReindex
import MSSC.KronIndex
import MSSC.Apply

/-!
Materialize a sparse list of weighted words by one array update per
occurrence. Empty coordinates read as zero. Repeated coordinates add,
so the resulting dense contraction agrees with the two sparse dot
products even in the presence of cancellation.
-/
namespace MSSC.Kron
variable {p q s n : Nat}

def scatterArray (xs : Tensor.Inputs (Fin p) n) : Array Int :=
  xs.foldr (fun a v => v.modify (index a.1).val (a.2 + ·)) (Array.replicate (p^n) 0)

theorem scatterArray_size (xs : Tensor.Inputs (Fin p) n) :
    (scatterArray xs).size = p^n := by
  induction xs with
  | nil => simp [scatterArray]
  | cons a xs ih =>
    rw [scatterArray,List.foldr_cons,Array.size_modify]
    exact ih

def readArray (v : Array Int) (x : Word p n) : Int :=
  v[(index x).val]?.getD 0

/-- Separate array construction from the word-indexed read function. -/
def scatter (xs : Tensor.Inputs (Fin p) n) : Word p n → Int :=
  readArray (scatterArray xs)

theorem scatter_nil (x : Word p n) : scatter [] x = 0 := by
  simp [scatter,readArray,scatterArray]

theorem scatter_cons (a : Word p n) (c : Int) (xs : Tensor.Inputs (Fin p) n) (x : Word p n) :
    scatter ((a,c)::xs) x = (if index a = index x then c else 0) + scatter xs x := by
  have h : (index x).val < (scatterArray xs).size := by
    rw [scatterArray_size]
    exact (index x).isLt
  have step : scatterArray ((a,c)::xs) =
      (scatterArray xs).modify (index a).val (c + ·) := by
    rw [scatterArray,List.foldr_cons]
    rfl
  simp only [scatter,readArray,step,Array.getElem?_modify,Array.getElem?_eq_getElem h]
  by_cases eq : index a = index x
  · simp [eq]
  · have ne : (index a).val ≠ (index x).val := fun he => eq (Fin.ext he)
    simp [ne,eq]

theorem sum_scatter (xs : Tensor.Inputs (Fin p) n) (f : Word p n → Int) :
    sum p n (fun x => scatter xs x * f x) = Tensor.dot xs f := by
  induction xs with
  | nil =>
    exact sum_eq_zero _ (fun x => by rw [scatter_nil,Int.zero_mul])
  | cons a xs ih =>
    obtain ⟨a,c⟩ := a
    have off (x : Word p n) (ne : x ≠ a) :
        (if index a = index x then c else 0) * f x = 0 := by
      have diff : index a ≠ index x := by
        intro eq
        apply ne
        exact (unindex_index x).symm.trans ((congrArg unindex eq.symm).trans (unindex_index a))
      rw [ite_eq_right diff,Int.zero_mul]
    simp only [scatter_cons,Int.add_mul,sum_add,ih,Tensor.dot_cons]
    rw [sum_single a _ off,ite_eq_left rfl]

theorem full_scatter (T : Tensor3 p q s) (xs : Tensor.Inputs (Fin p) n)
    (ys : Tensor.Inputs (Fin q) n) (z : Word s n) :
    Factor.full T (scatter xs) (scatter ys) z = Tensor.dense T xs ys z := by
  simp only [Factor.full,Tensor.dense,Int.mul_assoc,sum_left,sum_scatter]

end MSSC.Kron
