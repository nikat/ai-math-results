import MSSC.ChooseRestart
import MSSC.ChooseScan

/-! Reset the inner scan for the next rank without disturbing
the cursor or count of the output loop. -/
namespace MSSC.RAM.Flow.QuotaK
open Covering.Quota

variable {H W n a b r h q C S v w i j N : Nat} {m t : Mem}
  {xs ys : List Nat}

variable {ps : List Piece} {A B : Nat} {side : Bool}

structure StateAt (m : Mem) (a b A B N q r : Nat) : Prop where
  zero : m 2 = 0
  one : m 3 = 1
  first : m 4 = A
  second : m 5 = B
  dst : m 23 = b
  rem : m 24 = r
  src : m 25 = a
  len : m 26 = N
  index : m 27 = q

def one := Cmd.seq restart scan

theorem one_eval (h : StateAt m a b A B ps.length q r) (src : Input m a ps)
    (lt : q < volume ps) (size : width ps ≤ n) (sum : mass ps ≤ 2^n)
    (bits : 2*n+4 ≤ W) (lo : 80 ≤ a) (last : Addr H W (a+cells ps)) :
    ∃ t l, l ≤ 4+price ps ∧ Eval H W one m t l ∧ t 18 = ↑(unrank ps q) ∧ Fixed m t := by
  have bound := Nat.le_trans (volume_le ps) (Nat.pow_le_pow_right (by decide) size)
  obtain ⟨s,ev,ptr,c,k,d,fr⟩ := restart_eval h.src h.len h.index h.zero
    (last.down (by omega)) (last.down (by omega)) (last.down (by unfold cells; omega))
    (Nat.le_trans (Kron.width_of_pow (m:=n) (by omega)) (by omega))
  have ctrl : Control s a ps.length q 0 :=
    ⟨(fr _ (by decide)).trans h.zero,(fr _ (by decide)).trans h.one,ptr,d,c,k⟩
  obtain ⟨t,l,time,run,out,keep⟩ := scan_eval ctrl (src.change (fun j hj _ => fr j (by omega)))
    lt size (by omega) bits lo last
  rw [Nat.zero_add] at out
  exact ⟨_,_,by omega,ev.seq run,out,fun j hj => (keep j hj).trans (fr j (by omega))⟩

end MSSC.RAM.Flow.QuotaK
