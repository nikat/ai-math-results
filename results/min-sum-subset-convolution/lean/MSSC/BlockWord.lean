import MSSC.Kronecker

/-!
The last block occupies the final k consecutive positions, following
the indexing convention of Tensor.product. Both maps also work for an
empty alphabet, zero blocks, or zero block width.
-/
namespace MSSC.Kron

universe u v w
variable {k d : Nat} {X : Type u} {Y : Type v} {Z : Type w}

def unpack : {k d : Nat} → {X : Type u} → (Fin d → Fin k → X) → Fin (k*d) → X
  | _, 0, _, _ => Fin.elim0
  | k, d+1, X, x => Fin.addCases (m:=k*d) (n:=k) (motive:=fun _ => X)
      (unpack (fun j : Fin d => x j.castSucc)) (x (Fin.last d))

def pack : {k d : Nat} → {X : Type u} → (Fin (k*d) → X) → Fin d → Fin k → X
  | _, 0, _, _ => Fin.elim0
  | k, d+1, X, x => Fin.lastCases (motive:=fun _ => Fin k → X)
      (fun i => x (i.natAdd (k*d)))
      (pack (d:=d) (fun i => x (i.castAdd k)))

theorem unpack_castAdd (x : Fin (d+1) → Fin k → X) (i : Fin (k*d)) :
    unpack x (i.castAdd k) = unpack (fun j : Fin d => x j.castSucc) i := by
  rw [unpack,Fin.addCases_left]

theorem unpack_natAdd (x : Fin (d+1) → Fin k → X) (i : Fin k) :
    unpack x (i.natAdd (k*d)) = x (Fin.last d) i := by
  rw [unpack,Fin.addCases_right]

theorem pack_last (x : Fin (k*(d+1)) → X) :
    pack x (Fin.last d) = fun i => x (i.natAdd (k*d)) := by
  rw [pack,Fin.lastCases_last]

theorem pack_castSucc (x : Fin (k*(d+1)) → X) (j : Fin d) :
    pack x j.castSucc = pack (d:=d) (k:=k) (fun i => x (i.castAdd k)) j := by
  rw [pack,Fin.lastCases_castSucc]

theorem unpack_pack (x : Fin (k*d) → X) : unpack (pack x) = x := by
  induction d with
  | zero => funext i; exact Fin.elim0 i
  | succ d ih =>
    funext i
    change Fin (k*d+k) at i
    cases i using Fin.addCases with
    | left i => simp only [unpack_castAdd,pack_castSucc,ih]
    | right i => rw [unpack_natAdd,pack_last]

theorem pack_unpack (x : Fin d → Fin k → X) : pack (unpack x) = x := by
  induction d with
  | zero => funext i; exact Fin.elim0 i
  | succ d ih =>
    funext j
    cases j using Fin.lastCases with
    | last => simp only [pack_last,unpack_natAdd]
    | cast j => simp only [pack_castSucc,unpack_castAdd,ih]

theorem product_unpack (T : X → Y → Z → Int)
    (x : Fin d → Fin k → X) (y : Fin d → Fin k → Y) (z : Fin d → Fin k → Z) :
    Tensor.product d (fun j => Tensor.product k (fun i => T (x j i) (y j i) (z j i))) =
      Tensor.product (k*d) (fun i => T (unpack x i) (unpack y i) (unpack z i)) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change _ = Tensor.product (k*d+k) (fun i => T (unpack x i) (unpack y i) (unpack z i))
    rw [Tensor.product,Tensor.product_add (k*d) k]
    simp only [unpack_castAdd,unpack_natAdd,ih]

end MSSC.Kron
