import MSSC.KronExecute
import MSSC.KronIndex
import MSSC.KronReindex
import MSSC.KronBlock

/-! A rank decomposition of the k-th power acts on words of length k*d.
The reindexing uses both inverse laws, including at empty alphabets. -/
namespace MSSC.Kron
variable {p q s k d : Nat}

abbrev Plan (p q s k : Nat) := List (Tensor.Term (Fin p) (Fin q) (Fin s) k)

def factors (A : Plan p q s k) : Factor (p^k) (q^k) (s^k) A.length :=
  blockFactor A unindex unindex unindex

def grouped (k d : Nat) (f : Word p (k*d) → Int) : Grid (p^k) d :=
  columns _ d fun x => f (ungroup x)

theorem grouped_full (T : Tensor3 p q s) (f : Word p (k*d) → Int)
    (g : Word q (k*d) → Int) (z : Word s (k*d)) :
    Factor.full (blockTensor T (b := k) (p := p^k) (q := q^k) (s := s^k)
      unindex unindex unindex)
      (fun x => f (ungroup x)) (fun y => g (ungroup y)) (group z) =
    Factor.full T f g z := by
  unfold Factor.full
  rw [← sum_reindex (ungroup (p:=p) (k:=k) (d:=d)) group group_ungroup ungroup_group]
  apply congrArg (sum (p^k) d)
  funext x
  rw [← sum_reindex (ungroup (p:=q) (k:=k) (d:=d)) group group_ungroup ungroup_group]
  apply congrArg (sum (q^k) d)
  funext y
  unfold blockTensor
  rw [product_unpack T (fun j => unindex (x j)) (fun j => unindex (y j))
    (fun j => unindex (group z j))]
  change _ * Tensor.product (k*d) (fun i =>
    T (ungroup x i) (ungroup y i) (ungroup (group z) i)) = _
  rw [ungroup_group]

theorem execute_grouped {T : Tensor3 p q s} {A : Plan p q s k} (ok : Tensor.Represents T A)
    (d : Nat) (f : Word p (k*d) → Int) (g : Word q (k*d) → Int) (z : Word s (k*d)) :
    read (s^k) d ((factors A).execute d (grouped k d f) (grouped k d g)).1 (group z) =
      Factor.full T f g z := by
  unfold factors
  rw [Factor.execute_correct (blockFactor_exact ok _ _ _)]
  have rf : read (p^k) d (grouped k d f) = fun x => f (ungroup x) :=
    funext (read_columns _ _ _)
  have rg : read (q^k) d (grouped k d g) = fun x => g (ungroup x) :=
    funext (read_columns _ _ _)
  rw [rf,rg]
  exact grouped_full T f g z

end MSSC.Kron
