import MSSC.PackWordIndex

/-! The sparse word supplied to a tensor call has a fixed alphabet
and variable length. Its index is computed digit by digit. -/
namespace MSSC.Edition2.Sparse
open Kron

variable {I J : Type} {S : Scope I} {D : Scope J} {p k n : Nat} {m : I → Nat}
    {x : ∀ i, Word p (m i)} {q : J → I}

structure Letters (S : Scope I) (m : I → Nat) (x : ∀ i, Word p (m i)) : Prop where
  len : Reads S m
  size : Poly S.n m
  get : ∀ {J : Type} {D : Scope J} {q : J → I}, View S D q →
    ∀ {j : ∀ i, Fin (m (q i))}, Reads D (fun i => (j i).val) →
      Reads D (fun i => (x (q i) (j i)).val)

theorem Letters.view (a : Letters S m x) (ctx : View S D q) :
    Letters D (fun i => m (q i)) (fun i => x (q i)) :=
  ⟨a.len.view ctx,a.size.view ctx,fun c _ h => a.get (ctx.trans c) h⟩

def headIndex (v : Word p n) (j : Nat) :=
  if hj : j ≤ n then (index (trim hj v)).val else 0

theorem head_last (v : Word p n) (i : Fin n) :
    headIndex v (i.val+1) = p*headIndex v i.val + (v i).val := by
  rw [headIndex,dite_eq_left (show i.val+1 ≤ n from i.isLt),headIndex,dite_eq_left (Nat.le_of_lt i.isLt),next]
  rfl

theorem head_limit (v : Word p n) (i : Fin n) : headIndex v i.val ≤ 2^(p*n) := by
  rw [headIndex,dite_eq_left (Nat.le_of_lt i.isLt),Nat.pow_mul]
  exact Nat.le_trans (Nat.le_of_lt (Fin.isLt _)) (Nat.le_trans
    (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _)
    (Nat.pow_le_pow_right (Nat.two_pow_pos _) (Nat.le_of_lt i.isLt)))

theorem Letters.index_read (a : Letters S m x) :
    Reads S (fun i => (index (x i)).val) := by
  let d := fun i j => (↑(headIndex (x i) j):Int)
  have start : Read S (fun i => d i 0) :=
    (Read.literal _ 0).congr fun _ => by simp [d,headIndex,index]
  have val : Short (fun j : Cursor m => S.n j.1) (fun j => d j.1 j.2.val) :=
    short_of_power (((Poly.const _ p).mul a.size).pre Sigma.fst) fun i =>
      head_limit (x i.1) i.2
  have acc : Reads (S.fold m d) (fun j => headIndex (x j.1) j.2.val) :=
    Read.acc (S:=S) (d:=d) val
  have get := a.get (View.fold S m d) (j:=fun i => i.2) (Read.fold_index a.len d)
  have nxt := (((Reads.const _ p).mul acc).add get).congr (v:=fun i =>
    headIndex (x i.1) (i.2.val+1)) (fun i => (head_last (x i.1) i.2).symm)
  exact (Read.fold (d:=d) a.len a.size start nxt).congr fun i => by
    rw [show d i (m i) = ↑(headIndex (x i) (m i)) from rfl,headIndex,dite_eq_left (Nat.le_refl _)]
    rfl

theorem slot_read (h : 0 < k) (a : Fin p) (len : Reads S m)
    (idx : Reads S (fun i => (index (x i)).val)) :
    Reads S (fun i => slot h a (x i)) := by
  have group := (len.div (.const _ k)).add (.const _ 1)
  have extra := ((Reads.const _ k).mul group).sub len
  have fixed := extra.finite (m:=k) fun i => by
    change k * (m i/k+1)-m i ≤ k
    rw [Nat.mul_succ]
    have := Nat.mul_div_le (m i) k
    omega
  exact (((fixed.select (fun j => p^j)).mul idx).add
    (fixed.select (fun j => (index (fun _ : Fin j => a)).val))).congr
      fun i => (slot_value h a (x i)).symm

theorem Letters.slot_read (a : Letters S m x) (h : 0 < k) (pad : Fin p) :
    Reads S (fun i => slot h pad (x i)) := Sparse.slot_read h pad a.len a.index_read

end MSSC.Edition2.Sparse
