import MSSC.ChooseState

/-! Reset the decoder between ranks and advance the outer counter. -/
namespace MSSC.RAM.Flow.QuotaK
open Covering.Quota

variable {H W n a b r h q C S v w i j N : Nat} {m t : Mem}
  {xs ys : List Nat}

def restart : Cmd :=
  .seq (.op (.add 17 25 2))
  (.seq (.op (.add 20 26 2))
  (.seq (.op (.add 21 27 2))
  (.op (.literal 18 0))))

theorem restart_eval
    (base : m 25 = a) (size : m 26 = N) (index : m 27 = q) (zero : m 2 = 0)
    (regs : Addr H W 79) (ptr : Addr H W a) (cnt : Addr H W N) (rank : Data W (q : Int)) :
    ∃ t, Eval H W restart m t 4 ∧
      t 17 = ↑a ∧ t 20 = ↑N ∧ t 21 = ↑q ∧ t 18 = 0 ∧
      (∀ j, j < 17 ∨ 21 < j → t j = m j) := by
  have lo (j : Nat) (hj : j ≤ 79) : Addr H W j := regs.down hj
  let u1 := write m 17 ↑a
  have e0 := Eval.binary .add (m:=m) (lo 17 (by decide)) (lo 25 (by decide)) (lo 2 (by decide))
    ptr.data (by simp [Bin.apply,base,zero])
  let u2 := write u1 20 ↑N
  have e1 := Eval.binary .add (m:=u1) (lo 20 (by decide)) (lo 26 (by decide)) (lo 2 (by decide))
    cnt.data (by simp [Bin.apply,u1,write,size,zero])
  let u3 := write u2 21 ↑q
  have e2 := Eval.binary .add (m:=u2) (lo 21 (by decide)) (lo 27 (by decide)) (lo 2 (by decide))
    rank (by simp [Bin.apply,u2,u1,write,index,zero])
  let u4 := write u3 18 0
  have e3 : Eval H W (.op (.literal 18 0)) u3 u4 1 :=
    .op (.literal (lo 18 (by decide)) (lo 0 (by decide)).data)
  refine ⟨u4, e0.seq (e1.seq (e2.seq (e3))),
    ?_,?_,?_,?_,?_⟩
  · simp [u4,u3,u2,u1,write]
  · simp [u4,u3,u2,write]
  · simp [u4,u3,write]
  · simp [u4]
  · intro j hj
    simp [u4,u3,u2,u1,write,
      show j ≠ 17 by omega,show j ≠ 20 by omega,show j ≠ 21 by omega,show j ≠ 18 by omega]

def advance : Cmd :=
  .seq (.op (.sub 24 24 3))
  (.op (.add 27 27 3))

theorem advance_eval
    (rem : m 24 = ↑(r+1 : Nat)) (index : m 27 = q) (one : m 3 = 1)
    (regs : Addr H W 79) (cnt : Addr H W r) (rank : Data W (↑(q+1:Nat))) :
    ∃ t, Eval H W advance m t 2 ∧
      t 24 = ↑r ∧ t 27 = ↑(q+1:Nat) ∧
      (∀ j, j ≠ 24 ∧ j ≠ 27 → t j = m j) := by
  have lo (j : Nat) (hj : j ≤ 79) : Addr H W j := regs.down hj
  let u1 := write m 24 ↑r
  have e0 := Eval.binary .sub (m:=m) (lo 24 (by decide)) (lo 24 (by decide)) (lo 3 (by decide))
    cnt.data (by simp [Bin.apply,rem,one])
  let u2 := write u1 27 ↑(q+1:Nat)
  have e1 := Eval.binary .add (m:=u1) (lo 27 (by decide)) (lo 27 (by decide)) (lo 3 (by decide))
    rank (by simp [Bin.apply,u1,write,index,one])
  refine ⟨u2, e0.seq (e1),
    ?_,?_,?_⟩
  · simp [u2,u1,write]
  · simp [u2]
  · intro j hj
    simp [u2,u1,write,
      show j ≠ 24 by omega,show j ≠ 27 by omega]

end MSSC.RAM.Flow.QuotaK
