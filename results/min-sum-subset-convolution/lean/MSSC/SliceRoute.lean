import MSSC.SliceTransform

/-! Prepare two pairs of pointers. Registers 26 and 27 contain the
first pair, 28 and 30 the second pair, and 29 the common power. -/
namespace MSSC.RAM.Flow.SliceK

variable {p q r a b c d H W k w n R : Nat} {m t v : Mem} {f g : Nat → Int}


def loadLeft : Cmd := .seq (.op (.add 20 26 2)) (.op (.add 21 27 2))

def loadRight : Cmd :=
  .seq (.op (.add 31 20 2)) (.seq (.op (.add 32 21 2))
    (.seq (.op (.add 20 28 2)) (.op (.add 21 30 2))))

theorem loadLeft_eval (free : Buffers H W a b R) (zero : m 2 = 0)
    (src : m 26 = a) (dst : m 27 = b) :
    ∃ t, Eval H W loadLeft m t 2 ∧ t 20 = a ∧ t 21 = b ∧
      (∀ j, j ≠ 20 → j ≠ 21 → t j = m j) := by
  have reg := free.last.down (j:=27) (by have := free.src; omega)
  have e1 := Eval.binary .add (m:=m) (reg.down (j:=20) (by decide))
    (reg.down (j:=26) (by decide)) (reg.down (j:=2) (by decide)) (free.last.down (j:=a) (by omega)).data
    (by simp [Bin.apply,src,zero])
  let x1 := write m 20 (a : Nat)
  have e2 := Eval.binary .add (m:=x1) (reg.down (j:=21) (by decide))
    (reg.down (j:=27) (by decide)) (reg.down (j:=2) (by decide)) (free.far.down (j:=b) (by omega)).data
    (by simp [Bin.apply,x1,write,dst,zero])
  let x2 := write x1 21 (b : Nat)
  refine ⟨x2,e1.seq e2,by simp [x2,x1,write],write_same ..,?_⟩
  intro j hj hk
  simp [x2,x1,write,hj,hk]

theorem loadRight_eval (left : Buffers H W a b R) (right : Buffers H W c d R)
    (zero : m 2 = 0) (x : m 20 = a) (y : m 21 = b) (src : m 28 = c) (dst : m 30 = d) :
    ∃ t, Eval H W loadRight m t 4 ∧ t 31 = a ∧ t 32 = b ∧ t 20 = c ∧ t 21 = d ∧
      (∀ j, j ≠ 20 → j ≠ 21 → j ≠ 31 → j ≠ 32 → t j = m j) := by
  have reg := left.last.down (j:=33) (by have := left.src; omega)
  have e1 := Eval.binary .add (m:=m) (reg.down (j:=31) (by decide))
    (reg.down (j:=20) (by decide)) (reg.down (j:=2) (by decide)) (left.last.down (j:=a) (by omega)).data
    (by simp [Bin.apply,x,zero])
  let x1 := write m 31 (a : Nat)
  have e2 := Eval.binary .add (m:=x1) (reg.down (j:=32) (by decide))
    (reg.down (j:=21) (by decide)) (reg.down (j:=2) (by decide)) (left.far.down (j:=b) (by omega)).data
    (by simp [Bin.apply,x1,write,y,zero])
  let x2 := write x1 32 (b : Nat)
  have e3 := Eval.binary .add (m:=x2) (reg.down (j:=20) (by decide))
    (reg.down (j:=28) (by decide)) (reg.down (j:=2) (by decide)) (right.last.down (j:=c) (by omega)).data
    (by simp [Bin.apply,x2,x1,write,src,zero])
  let x3 := write x2 20 (c : Nat)
  have e4 := Eval.binary .add (m:=x3) (reg.down (j:=21) (by decide))
    (reg.down (j:=30) (by decide)) (reg.down (j:=2) (by decide)) (right.far.down (j:=d) (by omega)).data
    (by simp [Bin.apply,x3,x2,x1,write,dst,zero])
  let x4 := write x3 21 (d : Nat)
  refine ⟨x4,e1.seq (e2.seq (e3.seq e4)),?_,?_,?_,write_same ..,?_⟩
  · simp [x4,x3,x2,x1,write]
  · simp [x4,x3,x2,write]
  · simp [x4,x3,write]
  · intro j h₁ h₂ h₃ h₄
    simp [x4,x3,x2,x1,write,h₁,h₂,h₃,h₄]

end MSSC.RAM.Flow.SliceK
