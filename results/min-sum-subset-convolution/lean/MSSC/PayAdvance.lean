import MSSC.PayFrame

/-! The report cursor lives in register 55. The cell at d-1 keeps
the original pointer while the remaining-mask count decreases. -/
namespace MSSC.RAM.Flow.PayK
open Covering Covering.Tier AxisK ShiftK

variable {n β k q Q a b d H W A N : Nat} {f g h : Table n} {m t : Mem}
  (s : Plan n) {us : List (Mask.Addr s.D.bits)}

def beginScan := Cmd.seq ShiftK.init
  (.seq (.op (.sub 11 49 3)) (.seq (.op (.store 11 55)) (.op (.add 27 55 2))))

theorem beginScan_eval (ptr : m 49 = d) (count : m (d-3) = N) (src : m (d-2) = a)
    (dest : m 55 = b) (lo : 135 ≤ b) (sep : a+N ≤ b) (hi : b ≤ d-3)
    (last : Addr H W d) :
    ∃ t, Eval H W beginScan m t 11 ∧ Cursor t d a N b ∧ t 55 = b ∧ Frame s d m t := by
  have reg (j : Nat) (hj : j < 80) : Addr H W j := last.down (by omega)
  obtain ⟨v,ev,z,o,rem,_,_,fr⟩ := init_eval ptr count (by omega) last (last.down (by omega)).data
  have same (j : Nat) (hj : j = 49 ∨ j = 55 ∨ j = d-3 ∨ j = d-2) :=
    fr j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have endAt := last.down (j:=d-1) (by omega)
  have bd := (last.down (j:=b) (by omega)).data
  let x := write v 11 (d-1 : Nat)
  let y := write x (d-1) b
  have get := Eval.binary .sub (m:=v) (reg 11 (by decide)) (reg 49 (by decide)) (reg 3 (by decide))
    endAt.data (by simp [Bin.apply,(same 49 (by omega)).trans ptr,o] <;> omega)
  have cur : x 55 = b := (write_other (by decide) _ _).trans ((same 55 (by omega)).trans dest)
  have save := Eval.store (m:=x) (reg 11 (by decide)) (reg 55 (by decide))
    endAt bd (write_same ..) cur
  have dst : y 55 = b := (write_other (by omega) _ _).trans cur
  have add := Eval.binary .add (m:=y) (reg 27 (by decide)) (reg 55 (by decide))
    (reg 2 (by decide)) bd (by simp [Bin.apply,y,x,write,show 2 ≠ d-1 by omega,
      show 55 ≠ d-1 by omega,z,(same 55 (by omega)).trans dest])
  have safe (j : Nat) (hj : j ≠ 11) (ne : j ≠ 27) (nd : j ≠ d-1) :
      write y 27 b j = v j := by simp [y,x,write,hj,ne,nd]
  refine ⟨_,ev.seq (get.seq (save.seq add)),⟨?_,?_,?_,?_,?_,?_,write_same ..⟩,
    (write_other (by decide) _ _).trans dst,?_⟩
  · exact (safe _ (by omega) (by omega) (by omega)).trans z
  · exact (safe _ (by omega) (by omega) (by omega)).trans o
  · exact (safe _ (by omega) (by omega) (by omega)).trans rem
  · exact (safe _ (by omega) (by omega) (by omega)).trans ((same _ (by omega)).trans count)
  · exact (safe _ (by omega) (by omega) (by omega)).trans ((same _ (by omega)).trans src)
  · exact (write_other (by omega) _ _).trans (write_same ..)
  · intro j hj
    have far := KeyK.within_eq (s:=s) (d:=d)
    unfold stable KeyK.kept QuotaK.retained at hj
    exact (safe j (by omega) (by omega) (by omega)).trans
      (fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

def advance := Cmd.seq (.op (.literal 27 0)) ShiftK.finish

theorem advance_eval (ptr : m 49 = d) (count : m (d-3) = ↑(N+1 : Nat))
    (src : m (d-2) = a) (old : m (d-1) = A) (z : m 2 = 0) (one : m 3 = 1)
    (lo : 135 ≤ A) (sep : a+(N+1) ≤ d-3) (hi : A ≤ d-3) (last : Addr H W d) :
    ∃ t, Eval H W advance m t 13 ∧ Cursor t d (a+1) N A ∧ Frame s d m t := by
  let v := write m 27 0
  have zero : Data W 0 := (last.down (j:=0) (by omega)).data
  have clear : Eval H W (.op (.literal 27 0)) m v 1 :=
    .op (.literal (last.down (by omega)) zero)
  have same (j : Nat) (hj : j ≠ 27) : v j = m j := write_other hj _ _
  obtain ⟨t,run,left,next,acc,reg,out,zero,unit,keep⟩ := finish_eval (C:=0)
    ((same _ (by decide)).trans ptr) ((same _ (by omega)).trans count)
    ((same _ (by omega)).trans src) ((same _ (by omega)).trans old) (write_same ..)
    ((same _ (by decide)).trans z) ((same _ (by decide)).trans one) (by omega)
    (by omega) last (last.down (by omega)).data (last.down (by omega)).data (last.down (by omega)).data
  refine ⟨_,clear.seq run,⟨zero,unit,reg,left,next,acc,out⟩,?_⟩
  intro j hj
  have far := KeyK.within_eq (s:=s) (d:=d)
  unfold stable KeyK.kept QuotaK.retained at hj
  exact (keep j (by omega) (by omega) (by omega) (by omega) (by omega)).trans (same j (by omega))

end MSSC.RAM.Flow.PayK
