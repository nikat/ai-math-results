import MSSC.CellSumCore

/-! Switch from the weight table to the list of open labels, then to
the signed reports. -/
namespace MSSC.RAM.Flow.CellSumK
open Covering Covering.Tier Mixed ExactFilter

variable {n β k J t i V H W T d b : Nat} {f g h : Table n} {v m : Mem}
    {R : Nat → Prop} {c : Cmd}
    (s : Tier.Plan n) (F : Fin n → Bool) (opened : Join.Label n → Bool)
    (maps : Nat → MapSpec n)


variable {a r q p u M C B x : Nat} {ls : List (Join.Label n)} {zs : List OrderK.Report}

def toLabels : Cmd :=
  .seq (.op (.add 21 34 2))
  (.seq (.op (.add 29 33 2))
  (.op (.add 36 25 2)))

theorem toLabels_eval
    (regs : Addr H W 79) (zero : m 2 = 0) (labels : m 34 = r)
    (base : m 33 = a) (masks : m 25 = M)
    (dr : Data W (r : Int)) (da : Data W (a : Int)) (dm : Data W (M : Int)) :
    ∃ t, Eval H W toLabels m t 3 ∧
      t 21 = (r : Int) ∧ t 29 = (a : Int) ∧ t 36 = (M : Int) ∧
      (∀ j, j ≠ 21 ∧ j ≠ 29 ∧ j ≠ 36 → t j = m j) := by
  have lo (j : Nat) (hj : j ≤ 79) : Addr H W j := regs.down hj
  let u1 := write m 21 (r : Int)
  have e0 := Eval.binary .add (m:=m) (lo 21 (by decide)) (lo 34 (by decide)) (lo 2 (by decide))
    dr (by simp [Bin.apply,labels,zero])
  let u2 := write u1 29 (a : Int)
  have e1 := Eval.binary .add (m:=u1) (lo 29 (by decide)) (lo 33 (by decide)) (lo 2 (by decide))
    da (by simp [Bin.apply,u1,write,base,zero])
  let u3 := write u2 36 (M : Int)
  have e2 := Eval.binary .add (m:=u2) (lo 36 (by decide)) (lo 25 (by decide)) (lo 2 (by decide))
    dm (by simp [Bin.apply,u2,u1,write,masks,zero])
  refine ⟨u3, e0.seq (e1.seq (e2)),
    ?_,?_,?_,?_⟩
  · simp [u3,u2,u1,write]
  · simp [u3,u2,write]
  · simp [u3]
  · intro j hj
    simp [u3,u2,u1,write,
      show j ≠ 21 by omega,show j ≠ 29 by omega,show j ≠ 36 by omega]

def toTags : Cmd :=
  .seq (.op (.add 4 37 2))
  (.seq (.op (.add 21 38 2))
  (.op (.add 25 39 2)))

theorem toTags_eval
    (regs : Addr H W 79) (zero : m 2 = 0) (field : m 37 = B)
    (tags : m 38 = q) (len : m 39 = C)
    (db : Data W (B : Int)) (dq : Data W (q : Int)) (dc : Data W (C : Int)) :
    ∃ t, Eval H W toTags m t 3 ∧
      t 4 = (B : Int) ∧ t 21 = (q : Int) ∧ t 25 = (C : Int) ∧
      (∀ j, j ≠ 4 ∧ j ≠ 21 ∧ j ≠ 25 → t j = m j) := by
  have lo (j : Nat) (hj : j ≤ 79) : Addr H W j := regs.down hj
  let u1 := write m 4 (B : Int)
  have e0 := Eval.binary .add (m:=m) (lo 4 (by decide)) (lo 37 (by decide)) (lo 2 (by decide))
    db (by simp [Bin.apply,field,zero])
  let u2 := write u1 21 (q : Int)
  have e1 := Eval.binary .add (m:=u1) (lo 21 (by decide)) (lo 38 (by decide)) (lo 2 (by decide))
    dq (by simp [Bin.apply,u1,write,tags,zero])
  let u3 := write u2 25 (C : Int)
  have e2 := Eval.binary .add (m:=u2) (lo 25 (by decide)) (lo 39 (by decide)) (lo 2 (by decide))
    dc (by simp [Bin.apply,u2,u1,write,len,zero])
  refine ⟨u3, e0.seq (e1.seq (e2)),
    ?_,?_,?_,?_⟩
  · simp [u3,u2,u1,write]
  · simp [u3,u2,write]
  · simp [u3]
  · intro j hj
    simp [u3,u2,u1,write,
      show j ≠ 4 by omega,show j ≠ 21 by omega,show j ≠ 25 by omega]

end MSSC.RAM.Flow.CellSumK
