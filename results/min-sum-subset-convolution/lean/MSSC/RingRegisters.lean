import MSSC.RingRoom

namespace MSSC.RAM.Flow.RingK

variable {H W a b c x y z v N Q r n : Nat} {m : Mem}

def restore : Cmd :=
  .seq (.op (.literal 2 0))
  (.seq (.op (.literal 70 1))
  (.seq (.op (.add 26 64 2))
  (.seq (.op (.add 27 65 2))
  (.seq (.op (.add 28 66 2))
  (.op (.add 30 67 2))))))

theorem restore_eval
    (regs : Addr H W 79) (sx : m 64 = x) (sy : m 65 = y) (sz : m 66 = z) (sv : m 67 = v)
    (ax : Addr H W x) (ay : Addr H W y) (az : Addr H W z) (av : Addr H W v) :
    ∃ t, Eval H W restore m t 6 ∧
      t 2 = 0 ∧ t 70 = 1 ∧ t 26 = x ∧ t 27 = y ∧ t 28 = z ∧ t 30 = v ∧
      (∀ j, Cell j → t j = m j) := by
  have lo (j : Nat) (hj : j ≤ 79) : Addr H W j := regs.down hj
  let u1 := write m 2 0
  have e0 : Eval H W (.op (.literal 2 0)) m u1 1 :=
    .op (.literal (lo 2 (by decide)) (lo 0 (by decide)).data)
  let u2 := write u1 70 1
  have e1 : Eval H W (.op (.literal 70 1)) u1 u2 1 :=
    .op (.literal (lo 70 (by decide)) (lo 1 (by decide)).data)
  let u3 := write u2 26 x
  have e2 := Eval.binary .add (m:=u2) (lo 26 (by decide)) (lo 64 (by decide)) (lo 2 (by decide))
    ax.data (by simp [Bin.apply,u2,u1,write,sx])
  let u4 := write u3 27 y
  have e3 := Eval.binary .add (m:=u3) (lo 27 (by decide)) (lo 65 (by decide)) (lo 2 (by decide))
    ay.data (by simp [Bin.apply,u3,u2,u1,write,sy])
  let u5 := write u4 28 z
  have e4 := Eval.binary .add (m:=u4) (lo 28 (by decide)) (lo 66 (by decide)) (lo 2 (by decide))
    az.data (by simp [Bin.apply,u4,u3,u2,u1,write,sz])
  let u6 := write u5 30 v
  have e5 := Eval.binary .add (m:=u5) (lo 30 (by decide)) (lo 67 (by decide)) (lo 2 (by decide))
    av.data (by simp [Bin.apply,u5,u4,u3,u2,u1,write,sv])
  refine ⟨u6, e0.seq (e1.seq (e2.seq (e3.seq (e4.seq (e5))))),
    ?_,?_,?_,?_,?_,?_,?_⟩
  · simp [u6,u5,u4,u3,u2,u1,write]
  · simp [u6,u5,u4,u3,u2,write]
  · simp [u6,u5,u4,u3,write]
  · simp [u6,u5,u4,write]
  · simp [u6,u5,write]
  · simp [u6]
  · intro j hj
    unfold Cell FoldK.reserved at hj
    simp [u6,u5,u4,u3,u2,u1,write,
      show j ≠ 2 by omega,show j ≠ 70 by omega,show j ≠ 26 by omega,show j ≠ 27 by omega,show j ≠ 28 by omega,show j ≠ 30 by omega]

def advance : Cmd :=
  .seq (.op (.literal 2 0))
  (.seq (.op (.literal 3 1))
  (.seq (.op (.add 72 72 46))
  (.seq (.op (.add 73 73 46))
  (.seq (.op (.add 74 74 3))
  (.op (.sub 71 71 3))))))

theorem advance_eval
    (regs : Addr H W 79) (src : m 72 = a) (other : m 73 = c) (dst : m 74 = b)
    (rem : m 71 = ↑(r+1 : Nat)) (len : m 46 = Q) (ax : Addr H W (a+Q))
    (ay : Addr H W (c+Q)) (az : Addr H W (b+1)) (ar : Addr H W r) :
    ∃ t, Eval H W advance m t 6 ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 72 = ↑(a+Q : Nat) ∧ t 73 = ↑(c+Q : Nat) ∧ t 74 = ↑(b+1 : Nat) ∧ t 71 = r ∧
      (∀ j, j < 2 ∨ 3 < j ∧ (j < 71 ∨ 74 < j) → t j = m j) := by
  have lo (j : Nat) (hj : j ≤ 79) : Addr H W j := regs.down hj
  let u1 := write m 2 0
  have e0 : Eval H W (.op (.literal 2 0)) m u1 1 :=
    .op (.literal (lo 2 (by decide)) (lo 0 (by decide)).data)
  let u2 := write u1 3 1
  have e1 : Eval H W (.op (.literal 3 1)) u1 u2 1 :=
    .op (.literal (lo 3 (by decide)) (lo 1 (by decide)).data)
  let u3 := write u2 72 ↑(a+Q : Nat)
  have e2 := Eval.binary .add (m:=u2) (lo 72 (by decide)) (lo 72 (by decide)) (lo 46 (by decide))
    ax.data (by simp [Bin.apply,u2,u1,write,src,len])
  let u4 := write u3 73 ↑(c+Q : Nat)
  have e3 := Eval.binary .add (m:=u3) (lo 73 (by decide)) (lo 73 (by decide)) (lo 46 (by decide))
    ay.data (by simp [Bin.apply,u3,u2,u1,write,other,len])
  let u5 := write u4 74 ↑(b+1 : Nat)
  have e4 := Eval.binary .add (m:=u4) (lo 74 (by decide)) (lo 74 (by decide)) (lo 3 (by decide))
    az.data (by simp [Bin.apply,u4,u3,u2,u1,write,dst])
  let u6 := write u5 71 r
  have e5 := Eval.binary .sub (m:=u5) (lo 71 (by decide)) (lo 71 (by decide)) (lo 3 (by decide))
    ar.data (by simp [Bin.apply,u5,u4,u3,u2,u1,write,rem])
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
      show j ≠ 2 by omega,show j ≠ 3 by omega,show j ≠ 72 by omega,show j ≠ 73 by omega,show j ≠ 74 by omega,show j ≠ 71 by omega]

end MSSC.RAM.Flow.RingK
