import MSSC.PackLittleWord

/-! Compile static lookup tables letter by letter. Arithmetic on
whole words pays only for the actual number of digits. -/
namespace MSSC.Edition2
open Kron

variable {I J : Type} {S : Scope I} {D : Scope J} {p q r : Nat}

theorem Reads.toFin {f : I → Fin p} (read : Reads S (fun i => (f i).val)) :
    FiniteRead S f := by
  refine ⟨⟨List.finRange p,fun _ => List.mem_finRange _⟩,?_⟩
  intro F
  have m := read.finite (m:=p) fun i => Nat.le_of_lt (f i).isLt
  exact (m.select (fun j => if h : j < p then F ⟨j,h⟩ else 0)).congr
    fun i => by rw [dite_eq_left (f i).isLt]

namespace Sparse.Letters
variable {n z : I → Nat} {x : ∀ i, Word p (n i)} {y : ∀ i, Word q (n i)}
  {s : J → I} (a : Letters S n x)

theorem of_code {v : ∀ i, Fin (p^n i)} (len : Reads S n) (size : Poly S.n n)
    (h : Reads S (fun i => (v i).val)) :
    Letters S n (fun i => Little.digits (v i)) := by
  refine ⟨len,size,?_⟩
  intro U D t ctx j idx
  exact ((h.view ctx).digit (.const _ p) idx ((size.view ctx).le
    fun i => Nat.le_of_lt (j i).isLt)).congr fun _ => (Little.digit ..).symm

theorem of_field (b : Nat) (len : Reads S n) (size : Poly S.n n) (h : Reads S z) :
    Letters S n (fun i => Little.field b (z i)) := by
  refine ⟨len,size,?_⟩
  intro U D t ctx j idx
  have small : Poly D.n (fun i => (j i).val) := (size.view ctx).le fun i => Nat.le_of_lt (j i).isLt
  exact ((h.view ctx).digit (.const _ (2^b)) idx small).congr fun i => by
    simp only [Little.field,Binary.part,Nat.pow_mul]

include a

theorem finite (ctx : View S D s) {j : ∀ i, Fin (n (s i))}
    (idx : Reads D (fun i => (j i).val)) : FiniteRead D (fun i => x (s i) (j i)) :=
  (a.get ctx idx).toFin

theorem map (f : Fin p → Fin q) :
    Letters S n (fun i j => f (x i j)) :=
  ⟨a.len,a.size,fun ctx _ idx => (a.finite ctx idx).select (fun j => (f j).val)⟩

theorem pair (b : Letters S n y) (f : Fin p → Fin q → Fin r) :
    Letters S n (fun i j => f (x i j) (y i j)) :=
  ⟨a.len,a.size,fun ctx _ idx =>
    ((a.finite ctx idx).combine (b.finite ctx idx) f).select Fin.val⟩

theorem code : Reads S (fun i => (Little.code (x i)).val) := by
  apply Letters.index_read
  refine ⟨a.len,a.size,?_⟩
  intro U D t ctx j idx
  exact a.get ctx (j:=fun i => (j i).rev) (((a.len.view ctx).sub (idx.add (.const _ 1))).congr
    fun _ => (Fin.val_rev _).symm)

end Sparse.Letters
end MSSC.Edition2
