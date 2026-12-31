import MSSC.ChunkCopy

/-! Reuse the header fields to set the two copy pointers. Only the
last block uses the kernel normalization. -/
namespace MSSC.RAM.Flow.ChunkK

variable {H W n a M r L b : Nat} {m : Mem} (final : Bool)

def move := Cmd.seq (.op (.add 36 (if final then 25 else 3) 2))
  (.seq (.op (.add 24 24 25))
  (.seq (.op (.add 11 30 30))
  (.seq (.op (.add 33 34 11))
  (.seq (.op (.add 25 11 30))
        (.op (.add 28 33 2))))))

theorem move_eval (zero : m 2 = 0) (one : m 3 = 1)
    (start : m 24 = a) (len : m 25 = M) (size : m 30 = L) (labels : m 34 = r)
    (low : 80 ≤ a) (sep : a+M+3*L ≤ r) (far : Addr H W (r+2*L)) :
    ∃ t, Eval H W (move final) m t 6 ∧
      t 24 = ↑(a+M : Nat) ∧ t 25 = ↑(3*L : Nat) ∧ t 28 = ↑(r+2*L : Nat) ∧
      t 33 = ↑(r+2*L : Nat) ∧ t 36 = ↑(if final then M else 1 : Nat) ∧
      (∀ j, StageK.copySafe j → j ≠ 33 → j ≠ 36 → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 36) : Addr H W j := far.down (by omega)
  let u := write m 36 (if final then M else 1 : Nat)
  let v := write u 24 (a+M : Nat)
  let s := write v 11 (2*L : Nat)
  let t := write s 33 (r+2*L : Nat)
  let x := write t 25 (3*L : Nat)
  have e₁ := Eval.binary .add (m:=m) (reg 36 (by decide))
    (reg (if final then 25 else 3) (by split <;> decide)) (reg 2 (by decide))
    (far.down (j:=if final then M else 1) (by split <;> omega)).data
    (by cases final <;> simp [Bin.apply,zero,one,len])
  have e₂ := Eval.binary .add (m:=u) (reg 24 (by decide))
    (reg 24 (by decide)) (reg 25 (by decide)) (far.down (j:=a+M) (by omega)).data
    (by simp [Bin.apply,u,write,start,len])
  have e₃ := Eval.binary .add (m:=v) (reg 11 (by decide))
    (reg 30 (by decide)) (reg 30 (by decide)) (far.down (j:=2*L) (by omega)).data
    (by simp [Bin.apply,v,u,write,size]; omega)
  have e₄ := Eval.binary .add (m:=s) (reg 33 (by decide))
    (reg 34 (by decide)) (reg 11 (by decide)) far.data
    (by simp [Bin.apply,s,v,u,write,labels])
  have e₅ := Eval.binary .add (m:=t) (reg 25 (by decide))
    (reg 11 (by decide)) (reg 30 (by decide)) (far.down (j:=3*L) (by omega)).data
    (by simp [Bin.apply,t,s,v,u,write,size]; omega)
  have e₆ := Eval.binary .add (m:=x) (reg 28 (by decide))
    (reg 33 (by decide)) (reg 2 (by decide)) far.data
    (by simp [Bin.apply,x,t,s,v,u,write,zero])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq e₆)))),?_,?_,write_same ..,?_,?_,?_⟩
  · simp [x,t,s,v,write]
  · simp [x,write]
  · simp [x,t,write]
  · simp [x,t,s,v,u,write]
  · intro j safe h₁ h₂
    obtain ⟨j₁,j₂,j₃,j₄⟩ := safe
    simp [x,t,s,v,u,write,j₁,j₂,j₃,j₄,h₁,h₂]

def rebase := Cmd.seq (.op (.add 29 28 2)) (.op (.sub 28 41 40))

theorem rebase_eval (zero : m 2 = 0) (dst : m 28 = b)
    (x : m 40 = ↑(132*2^n : Nat)) (y : m 41 = ↑(133*2^n : Nat))
    (low : 80 ≤ b) (large : 2^n ≤ b) (last : Addr H W b) :
    ∃ t, Eval H W rebase m t 2 ∧ t 29 = b ∧ t 28 = ↑(2^n : Nat) ∧
      (∀ j, j ≠ 28 → j ≠ 29 → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 41) : Addr H W j := last.down (by omega)
  have e₁ := Eval.binary .add (m:=m) (reg 29 (by decide))
    (reg 28 (by decide)) (reg 2 (by decide)) last.data (by simp [Bin.apply,dst,zero])
  have e₂ := Eval.binary .sub (m:=write m 29 b) (reg 28 (by decide))
    (reg 41 (by decide)) (reg 40 (by decide)) (last.down large).data
    (by simp [Bin.apply,write,x,y]; omega)
  refine ⟨_,e₁.seq e₂,by simp [write],write_same ..,?_⟩
  intro j hj hk
  simp [write,hj,hk]

end MSSC.RAM.Flow.ChunkK
