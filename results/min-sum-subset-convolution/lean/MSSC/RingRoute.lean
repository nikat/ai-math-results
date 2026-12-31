import MSSC.FlowStep

namespace MSSC.RAM.Flow.RingK

variable {H W a b c x y z v N Q r n : Nat} {m : Mem}

def enter : Cmd :=
  .seq (.op (.add 68 29 2))
  (.seq (.op (.div 69 22 46))
  (.seq (.op (.add 71 69 2))
  (.seq (.op (.add 72 31 2))
  (.seq (.op (.add 73 20 2))
  (.seq (.op (.add 74 32 2))
  (.seq (.op (.add 75 31 2))
  (.op (.add 76 32 2))))))))

theorem enter_eval
    (z : m 2 = 0) (src : m 31 = a) (spare : m 32 = b) (other : m 20 = c)
    (power : m 29 = n) (len : m 46 = Q) (count : m 22 = ↑(Q*N : Nat)) (pos : 0 < Q)
    (regs : Addr H W 79) (ha : Addr H W a) (hb : Addr H W b) (hc : Addr H W c)
    (hn : Data W (n : Int)) (hN : Addr H W N) :
    ∃ t, Eval H W enter m t 8 ∧
      t 68 = n ∧ t 69 = N ∧ t 71 = N ∧ t 72 = a ∧ t 73 = c ∧ t 74 = b ∧ t 75 = a ∧ t 76 = b ∧
      (∀ j, j < 68 ∨ 76 < j → t j = m j) := by
  have lo (j : Nat) (hj : j ≤ 79) : Addr H W j := regs.down hj
  let u1 := write m 68 n
  have e0 := Eval.binary .add (m:=m) (lo 68 (by decide)) (lo 29 (by decide)) (lo 2 (by decide))
    hn (by simp [Bin.apply,power,z])
  let u2 := write u1 69 N
  have e1 := Eval.binary .div (m:=u1) (lo 69 (by decide)) (lo 22 (by decide)) (lo 46 (by decide))
    hN.data (by simp [Bin.apply,u1,write,count,len,Int.mul_ediv_cancel_left _ (show (Q : Int) ≠ 0 by omega)])
  let u3 := write u2 71 N
  have e2 := Eval.binary .add (m:=u2) (lo 71 (by decide)) (lo 69 (by decide)) (lo 2 (by decide))
    hN.data (by simp [Bin.apply,u2,u1,write,z])
  let u4 := write u3 72 a
  have e3 := Eval.binary .add (m:=u3) (lo 72 (by decide)) (lo 31 (by decide)) (lo 2 (by decide))
    ha.data (by simp [Bin.apply,u3,u2,u1,write,src,z])
  let u5 := write u4 73 c
  have e4 := Eval.binary .add (m:=u4) (lo 73 (by decide)) (lo 20 (by decide)) (lo 2 (by decide))
    hc.data (by simp [Bin.apply,u4,u3,u2,u1,write,other,z])
  let u6 := write u5 74 b
  have e5 := Eval.binary .add (m:=u5) (lo 74 (by decide)) (lo 32 (by decide)) (lo 2 (by decide))
    hb.data (by simp [Bin.apply,u5,u4,u3,u2,u1,write,spare,z])
  let u7 := write u6 75 a
  have e6 := Eval.binary .add (m:=u6) (lo 75 (by decide)) (lo 31 (by decide)) (lo 2 (by decide))
    ha.data (by simp [Bin.apply,u6,u5,u4,u3,u2,u1,write,src,z])
  let u8 := write u7 76 b
  have e7 := Eval.binary .add (m:=u7) (lo 76 (by decide)) (lo 32 (by decide)) (lo 2 (by decide))
    hb.data (by simp [Bin.apply,u7,u6,u5,u4,u3,u2,u1,write,spare,z])
  refine ⟨u8, e0.seq (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7))))))),
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [u8,u7,u6,u5,u4,u3,u2,u1,write]
  · simp [u8,u7,u6,u5,u4,u3,u2,write]
  · simp [u8,u7,u6,u5,u4,u3,write]
  · simp [u8,u7,u6,u5,u4,write]
  · simp [u8,u7,u6,u5,write]
  · simp [u8,u7,u6,write]
  · simp [u8,u7,write]
  · simp [u8]
  · intro j hj
    simp [u8,u7,u6,u5,u4,u3,u2,u1,write,
      show j ≠ 68 by omega,show j ≠ 69 by omega,show j ≠ 71 by omega,show j ≠ 72 by omega,show j ≠ 73 by omega,show j ≠ 74 by omega,show j ≠ 75 by omega,show j ≠ 76 by omega]

def leave : Cmd :=
  .seq (.op (.literal 2 0))
  (.seq (.op (.literal 3 1))
  (.seq (.op (.add 20 76 2))
  (.seq (.op (.add 21 75 2))
  (.op (.add 29 68 2)))))

theorem leave_eval
    (power : m 68 = n) (src : m 75 = a) (spare : m 76 = b) (regs : Addr H W 79)
    (ha : Addr H W a) (hb : Addr H W b) (hn : Data W (n : Int)) :
    ∃ t, Eval H W leave m t 5 ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 20 = b ∧ t 21 = a ∧ t 29 = n ∧
      (∀ j, j < 2 ∨ 3 < j ∧ j ≠ 20 ∧ j ≠ 21 ∧ j ≠ 29 → t j = m j) := by
  have lo (j : Nat) (hj : j ≤ 79) : Addr H W j := regs.down hj
  let u1 := write m 2 0
  have e0 : Eval H W (.op (.literal 2 0)) m u1 1 :=
    .op (.literal (lo 2 (by decide)) (lo 0 (by decide)).data)
  let u2 := write u1 3 1
  have e1 : Eval H W (.op (.literal 3 1)) u1 u2 1 :=
    .op (.literal (lo 3 (by decide)) (lo 1 (by decide)).data)
  let u3 := write u2 20 b
  have e2 := Eval.binary .add (m:=u2) (lo 20 (by decide)) (lo 76 (by decide)) (lo 2 (by decide))
    hb.data (by simp [Bin.apply,u2,u1,write,spare])
  let u4 := write u3 21 a
  have e3 := Eval.binary .add (m:=u3) (lo 21 (by decide)) (lo 75 (by decide)) (lo 2 (by decide))
    ha.data (by simp [Bin.apply,u3,u2,u1,write,src])
  let u5 := write u4 29 n
  have e4 := Eval.binary .add (m:=u4) (lo 29 (by decide)) (lo 68 (by decide)) (lo 2 (by decide))
    hn (by simp [Bin.apply,u4,u3,u2,u1,write,power])
  refine ⟨u5, e0.seq (e1.seq (e2.seq (e3.seq (e4)))),
    ?_,?_,?_,?_,?_,?_⟩
  · simp [u5,u4,u3,u2,u1,write]
  · simp [u5,u4,u3,u2,write]
  · simp [u5,u4,u3,write]
  · simp [u5,u4,write]
  · simp [u5]
  · intro j hj
    simp [u5,u4,u3,u2,u1,write,
      show j ≠ 2 by omega,show j ≠ 3 by omega,show j ≠ 20 by omega,show j ≠ 21 by omega,show j ≠ 29 by omega]

end MSSC.RAM.Flow.RingK
