import MSSC.ChooseState

/-! If the requested rank is outside the initial interval, subtract
the interval size, reduce the quota and include the current weight. -/
namespace MSSC.RAM.Flow.QuotaK
open Covering.Quota

variable {H W n a b r h q C S v w i j N : Nat} {m t : Mem}
  {xs ys : List Nat}

def branch := Cmd.branch 16 2 accept reject

theorem skip_eval (p : Before m a r h q v w) (off : q < ways r h)
    (size : r+1 ≤ n) (bits : 2*n+4 ≤ W) (regs : Addr H W 79) :
    ∃ t, Eval H W branch m t 2 ∧ Cursor t (a+1) r h q v ∧ Preserve m t := by
  have small := Nat.le_trans (Kron.width_of_pow (m:=r) (v:=(ways r h : Int))
    (by simpa using ways_le r h)) (show r+2 ≤ W by omega)
  obtain ⟨t,run,val,fr⟩ := reject_eval p.zero p.skip regs small
  exact ⟨_,.elseNonpos (regs.down (by decide)) (by rw [p.test]; omega) run,
    ⟨(fr _ (by decide)).trans p.zero,(fr _ (by decide)).trans p.one,
      (fr _ (by decide)).trans p.left,(fr _ (by decide)).trans p.need,val,
      (fr _ (by decide)).trans p.rank,(fr _ (by decide)).trans p.ptr,(fr _ (by decide)).trans p.acc⟩,
    fun j hj => fr j (by omega)⟩

theorem take_eval (p : Before m a r (h+1) q v w) (off : ways r (h+1) ≤ q)
    (lt : q < ways (r+1) (h+1)) (size : r+1 ≤ n)
    (sum : v+w ≤ 2^n) (bits : 2*n+4 ≤ W) (regs : Addr H W 79) :
    ∃ t, Eval H W branch m t 6 ∧
      Cursor t (a+1) r h (q-ways r (h+1)) (v+w) ∧ Preserve m t := by
  have fit (i : Nat) (hi : i ≤ 2^n) : Data W (i : Int) :=
    Nat.le_trans (Kron.width_of_pow (m:=n) (by simpa using hi)) (by omega)
  have cap := Nat.le_trans (ways_le (r+1) (h+1)) (Nat.pow_le_pow_right (by decide) size)
  have valid := (ways_pos (r+1) (h+1)).mp (by omega)
  have : n < 2^n := Nat.lt_two_pow_self
  obtain ⟨t,ev,need,count,index,acc,fr⟩ := accept_eval p.one p.need p.count p.rank p.skip p.acc p.item
    off lt regs (fit _ (by omega)) (fit _ (by omega)) (fit _ (by omega)) (fit _ sum)
  rw [ways_succ,Nat.add_sub_cancel_left] at count
  have z := (fr _ (by decide)).trans p.zero
  exact ⟨_,.thenPos (regs.down (by decide)) (by rw [p.test]; omega) ev
    (regs.down (by decide)) (Int.le_of_eq z),
    ⟨z,(fr _ (by decide)).trans p.one,(fr _ (by decide)).trans p.left,
      need,count,index,(fr _ (by decide)).trans p.ptr,acc⟩,fun j hj => fr j (by omega)⟩

end MSSC.RAM.Flow.QuotaK
