import MSSC.ChooseHeader

/-! Initialize the radix pass and accumulate successive binomial factors. -/
namespace MSSC.RAM.Flow.QuotaK
open Covering.Quota

variable {H W n a b r h q C v w N A B : Nat} {m t : Mem}
  {ps : List Piece} {p : Piece}

def bump : Cmd :=
  .seq (.op (.add 17 19 11))
  (.seq (.op (.add 19 17 3))
  (.seq (.op (.sub 20 20 3))
  (.op (.mul 24 24 13))))

theorem bump_eval
    (ptr : m 19 = ↑(a+2 : Nat)) (len : m 11 = r) (one : m 3 = 1)
    (left : m 20 = ↑(N+1 : Nat)) (acc : m 24 = v) (count : m 13 = C)
    (regs : Addr H W 79) (mid : Addr H W (a+2+r)) (last : Addr H W (a+3+r))
    (fits : Addr H W N) (data : Data W ↑(v*C : Nat)) :
    ∃ t, Eval H W bump m t 4 ∧
      t 17 = ↑(a+2+r : Nat) ∧ t 19 = ↑(a+3+r : Nat) ∧ t 20 = ↑N ∧ t 24 = ↑(v*C : Nat) ∧
      (∀ j, j < 11 ∨ 24 < j ∨ j = 23 → t j = m j) := by
  have lo (j : Nat) (hj : j ≤ 79) : Addr H W j := regs.down hj
  let u1 := write m 17 ↑(a+2+r : Nat)
  have e0 := Eval.binary .add (m:=m) (lo 17 (by decide)) (lo 19 (by decide)) (lo 11 (by decide))
    mid.data (by simp [Bin.apply,ptr,len])
  let u2 := write u1 19 ↑(a+3+r : Nat)
  have e1 := Eval.binary .add (m:=u1) (lo 19 (by decide)) (lo 17 (by decide)) (lo 3 (by decide))
    last.data (by simp [Bin.apply,u1,write,one] <;> omega)
  let u3 := write u2 20 ↑N
  have e2 := Eval.binary .sub (m:=u2) (lo 20 (by decide)) (lo 20 (by decide)) (lo 3 (by decide))
    fits.data (by simp [Bin.apply,u2,u1,write,left,one])
  let u4 := write u3 24 ↑(v*C : Nat)
  have e3 := Eval.binary .mul (m:=u3) (lo 24 (by decide)) (lo 24 (by decide)) (lo 13 (by decide))
    data (by simp [Bin.apply,u3,u2,u1,write,acc,count])
  refine ⟨u4, e0.seq (e1.seq (e2.seq (e3))),
    ?_,?_,?_,?_,?_⟩
  · simp [u4,u3,u2,u1,write]
  · simp [u4,u3,u2,write]
  · simp [u4,u3,write]
  · simp [u4]
  · intro j hj
    simp [u4,u3,u2,u1,write,
      show j ≠ 17 by omega,show j ≠ 19 by omega,show j ≠ 20 by omega,show j ≠ 24 by omega]

def initCounts : Cmd :=
  .seq (.op (.literal 2 0))
  (.seq (.op (.literal 3 1))
  (.seq (.op (.add 19 25 2))
  (.seq (.op (.add 20 26 2))
  (.seq (.op (.literal 24 1))
  (.op (.literal 27 0))))))

theorem initCounts_eval
    (ptr : m 25 = a) (len : m 26 = N)
    (regs : Addr H W 79) (base : Addr H W a) (fits : Addr H W N) :
    ∃ t, Eval H W initCounts m t 6 ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 19 = ↑a ∧ t 20 = ↑N ∧ t 24 = 1 ∧ t 27 = 0 ∧
      (∀ j, j < 2 ∨ 3 < j ∧ j < 11 ∨ 27 < j ∨ j = 23 ∨ j = 25 ∨ j = 26 → t j = m j) := by
  have lo (j : Nat) (hj : j ≤ 79) : Addr H W j := regs.down hj
  let u1 := write m 2 0
  have e0 : Eval H W (.op (.literal 2 0)) m u1 1 :=
    .op (.literal (lo 2 (by decide)) (lo 0 (by decide)).data)
  let u2 := write u1 3 1
  have e1 : Eval H W (.op (.literal 3 1)) u1 u2 1 :=
    .op (.literal (lo 3 (by decide)) (lo 1 (by decide)).data)
  let u3 := write u2 19 ↑a
  have e2 := Eval.binary .add (m:=u2) (lo 19 (by decide)) (lo 25 (by decide)) (lo 2 (by decide))
    base.data (by simp [Bin.apply,u2,u1,write,ptr])
  let u4 := write u3 20 ↑N
  have e3 := Eval.binary .add (m:=u3) (lo 20 (by decide)) (lo 26 (by decide)) (lo 2 (by decide))
    fits.data (by simp [Bin.apply,u3,u2,u1,write,len])
  let u5 := write u4 24 1
  have e4 : Eval H W (.op (.literal 24 1)) u4 u5 1 :=
    .op (.literal (lo 24 (by decide)) (lo 1 (by decide)).data)
  let u6 := write u5 27 0
  have e5 : Eval H W (.op (.literal 27 0)) u5 u6 1 :=
    .op (.literal (lo 27 (by decide)) (lo 0 (by decide)).data)
  refine ⟨u6, e0.seq (e1.seq (e2.seq (e3.seq (e4.seq (e5))))),
    ?_,?_,?_,?_,?_,?_,?_⟩
  · simp [u6,u5,u4,u3,u2,u1,write]
  · simp [u6,u5,u4,u3,u2,write]
  · simp [u6,u5,u4,u3,write]
  · simp [u6,u5,u4,write]
  · simp [u6,u5,write]
  · simp [u6]
  · intro j hj
    simp [u6,u5,u4,u3,u2,u1,write,
      show j ≠ 2 by omega,show j ≠ 3 by omega,show j ≠ 19 by omega,show j ≠ 20 by omega,show j ≠ 24 by omega,show j ≠ 27 by omega]

end MSSC.RAM.Flow.QuotaK
