import MSSC.ChooseAcc
import MSSC.ChooseRadix

/-! Fill one blank radix field. The accumulator bound includes all
remaining positions, even when an earlier factor was zero. -/
namespace MSSC.RAM.Flow.QuotaK
open Covering.Quota

variable {H W n a b r h q C v w N A B : Nat} {m t : Mem}
  {ps : List Piece} {p : Piece}

structure Progress (m : Mem) (a N v : Nat) : Prop where
  zero : m 2 = 0
  one : m 3 = 1
  ptr : m 19 = a
  len : m 20 = N
  acc : m 24 = v

def countOne := Cmd.seq header (.seq radix (.seq (.op (.store 19 13)) bump))

def stable (j : Nat) := j < 11 ∨ 24 < j ∨ j = 23

instance (j : Nat) : Decidable (stable j) := by unfold stable; infer_instance

theorem countOne_eval (h : Progress m a (N+1) v)
    (len : m a = r) (need : m (a+1) = q)
    (size : r ≤ n) (allowed : q ≤ n+1) (fit : v*ways r q ≤ 2^n)
    (bits : 2*n+7 ≤ W) (lo : 80 ≤ a) (last : Addr H W (a+3+r)) (cnt : Addr H W N) :
    ∃ t l, l ≤ 12*r+19 ∧ Eval H W countOne m t l ∧
      Progress t (a+3+r) N (v*ways r q) ∧ t (a+2) = ways r q ∧
      (∀ j, stable j → j ≠ a+2 → t j = m j) := by
  have fit' (i : Nat) (hi : i ≤ 2^n) : Data W (i : Int) :=
    Nat.le_trans (Kron.width_of_pow (m:=n) (by simpa using hi)) (by omega)
  have : n < 2^n := Nat.lt_two_pow_self
  have bound := Nat.le_trans (ways_le r q) (Nat.pow_le_pow_right (by decide) size)
  obtain ⟨s,ev,row,col,ptr,fr⟩ := header_eval h.ptr h.one len need lo
    (last.down (by omega)) (fit' _ (by omega)) (fit' _ (by omega))
  obtain ⟨u,l,time,run,ans,keep⟩ := radix_eval ((fr _ (by decide) (by decide) (by decide)).trans h.zero)
    ((fr _ (by decide) (by decide) (by decide)).trans h.one) row col (n:=n+1) (by omega)
    allowed (by omega) (last.down (by omega))
  have addr := (keep _ (by decide)).trans ptr
  let w := write u (a+2) (ways r q)
  have save : Eval H W (.op (.store 19 13)) u w 1 :=
    Eval.store (last.down (by omega)) (last.down (by omega)) (last.down (by omega))
      (fit' _ bound) addr ans
  have same (j : Nat) (hj : j < 11 ∨ 19 < j) (ne : j ≠ a+2) : w j = m j :=
    (write_other ne _ _).trans ((keep _ (by omega)).trans (fr _ (by omega) (by omega) (by omega)))
  obtain ⟨t,go,_,dst,rem,res,hold⟩ := bump_eval (m:=w)
    ((write_other (by omega) _ _).trans addr)
    ((write_other (by omega) _ _).trans ((keep _ (by decide)).trans row))
    ((same _ (by decide) (by omega)).trans h.one)
    ((same _ (by decide) (by omega)).trans h.len)
    ((same _ (by decide) (by omega)).trans h.acc)
    ((write_other (by omega) _ _).trans ans)
    (last.down (by omega)) (last.down (by omega)) last cnt (fit' _ fit)
  have frame (j : Nat) (hj : stable j) (ne : j ≠ a+2) : t j = m j := by
    unfold stable at hj
    exact (hold _ hj).trans (same _ (by omega) ne)
  exact ⟨_,_,by omega,ev.seq (run.seq (save.seq go)),
    ⟨(frame _ (by decide) (by omega)).trans h.zero,
      (frame _ (by decide) (by omega)).trans h.one,dst,rem,res⟩,
    (hold _ (by omega)).trans (write_same ..),frame⟩

end MSSC.RAM.Flow.QuotaK
