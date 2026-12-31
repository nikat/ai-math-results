import MSSC.FlowStep
import MSSC.KronWidth

/-! Read one coordinate weight from the list for this piece. -/
namespace MSSC.RAM.Flow.QuotaK

variable {H W n a b r h q C S v w i j N : Nat} {m t : Mem}

def fetch : Cmd := .seq (.op (.load 19 17)) (.op (.add 17 17 3))

theorem fetch_eval (ptr : m 17 = a) (one : m 3 = 1) (src : m a = w)
    (low : 80 ≤ a) (endIn : Addr H W (a+1)) (data : Data W (w : Int)) :
    ∃ t, Eval H W fetch m t 2 ∧ t 19 = w ∧ t 17 = ↑(a+1 : Nat) ∧
      (∀ j, j ≠ 17 → j ≠ 19 → t j = m j) := by
  have reg := endIn.down (j:=17) (by omega)
  let s := write m 19 w
  have e := Eval.load (endIn.down (j:=19) (by omega)) reg (endIn.down (by omega)) data ptr src
  have f := Eval.binary .add (m:=s) reg reg (endIn.down (j:=3) (by omega)) endIn.data
    (by simp [Bin.apply,s,write,ptr,one])
  exact ⟨_,e.seq f,by simp [s,write],write_same ..,fun j a b =>
    (write_other a _ _).trans (write_other b _ _)⟩

def accept : Cmd :=
  .seq (.op (.sub 12 12 3))
  (.seq (.op (.sub 13 13 15))
  (.seq (.op (.sub 14 14 15))
  (.op (.add 18 18 19))))

theorem accept_eval
    (one : m 3 = 1) (need : m 12 = ↑(h+1 : Nat)) (total : m 13 = C)
    (index : m 14 = q) (off : m 15 = S) (acc : m 18 = v) (item : m 19 = w)
    (lower : S ≤ q) (upper : q < C) (regs : Addr H W 79)
    (dh : Data W (h : Int)) (dc : Data W (↑(C-S : Nat))) (dq : Data W (↑(q-S : Nat)))
    (dv : Data W (↑(v+w : Nat))) :
    ∃ t, Eval H W accept m t 4 ∧
      t 12 = ↑h ∧ t 13 = ↑(C-S : Nat) ∧ t 14 = ↑(q-S : Nat) ∧ t 18 = ↑(v+w : Nat) ∧
      (∀ j, j < 12 ∨ 14 < j ∧ j ≠ 18 → t j = m j) := by
  have lo (j : Nat) (hj : j ≤ 79) : Addr H W j := regs.down hj
  let u1 := write m 12 ↑h
  have e0 := Eval.binary .sub (m:=m) (lo 12 (by decide)) (lo 12 (by decide)) (lo 3 (by decide))
    dh (by simp [Bin.apply,need,one])
  let u2 := write u1 13 ↑(C-S : Nat)
  have e1 := Eval.binary .sub (m:=u1) (lo 13 (by decide)) (lo 13 (by decide)) (lo 15 (by decide))
    dc (by simp [Bin.apply,u1,write,total,off,Int.natCast_sub (Nat.le_trans lower (Nat.le_of_lt upper))])
  let u3 := write u2 14 ↑(q-S : Nat)
  have e2 := Eval.binary .sub (m:=u2) (lo 14 (by decide)) (lo 14 (by decide)) (lo 15 (by decide))
    dq (by simp [Bin.apply,u2,u1,write,index,off,Int.natCast_sub lower])
  let u4 := write u3 18 ↑(v+w : Nat)
  have e3 := Eval.binary .add (m:=u3) (lo 18 (by decide)) (lo 18 (by decide)) (lo 19 (by decide))
    dv (by simp [Bin.apply,u3,u2,u1,write,acc,item])
  refine ⟨u4, e0.seq (e1.seq (e2.seq (e3))),
    ?_,?_,?_,?_,?_⟩
  · simp [u4,u3,u2,u1,write]
  · simp [u4,u3,u2,write]
  · simp [u4,u3,write]
  · simp [u4]
  · intro j hj
    simp [u4,u3,u2,u1,write,
      show j ≠ 12 by omega,show j ≠ 13 by omega,show j ≠ 14 by omega,show j ≠ 18 by omega]

def reject : Cmd := .op (.add 13 15 2)

theorem reject_eval (zero : m 2 = 0) (off : m 15 = S) (regs : Addr H W 79)
    (data : Data W (S : Int)) :
    ∃ t, Eval H W reject m t 1 ∧ t 13 = S ∧ (∀ j, j ≠ 13 → t j = m j) :=
  ⟨_,Eval.binary .add (m:=m) (regs.down (j:=13) (by decide)) (regs.down (j:=15) (by decide))
    (regs.down (j:=2) (by decide)) data (by simp [Bin.apply,off,zero]),
    write_same ..,fun _ h => write_other h _ _⟩

end MSSC.RAM.Flow.QuotaK
