import MSSC.FlowStep

/-! Start the binary passes and advance to the next bit by swapping
the two buffer pointers, doubling the divisor and reducing the count. -/
namespace MSSC.RAM.Flow.OrderK

variable {H W D a b r : Nat} {m : Mem}

def init : Cmd :=
  .seq (.op (.literal 2 0))
  (.seq (.op (.literal 3 1))
  (.seq (.op (.literal 4 2)) (.op (.literal 5 1))))

theorem init_eval (regs : Addr H W 23) :
    ∃ t, Eval H W init m t 4 ∧ t 2 = 0 ∧ t 3 = 1 ∧ t 4 = 2 ∧ t 5 = 1 ∧
      (∀ j, j < 2 ∨ 5 < j → t j = m j) := by
  let u := write m 2 0
  let v := write u 3 1
  let w := write v 4 2
  have e₁ : Eval H W (.op (.literal 2 0)) m u 1 :=
    .op (.literal (regs.down (by decide)) (regs.down (j:=0) (by decide)).data)
  have e₂ : Eval H W (.op (.literal 3 1)) u v 1 :=
    .op (.literal (regs.down (by decide)) (regs.down (j:=1) (by decide)).data)
  have e₃ : Eval H W (.op (.literal 4 2)) v w 1 :=
    .op (.literal (regs.down (by decide)) (regs.down (j:=2) (by decide)).data)
  have e₄ : Eval H W (.op (.literal 5 1)) w (write w 5 1) 1 :=
    .op (.literal (regs.down (by decide)) (regs.down (j:=1) (by decide)).data)
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq e₄)),?_,?_,?_,write_same ..,?_⟩
  · simp [w,v,u,write]
  · simp [w,v,write]
  · simp [w,write]
  · intro j hj
    simp [w,v,u,write,show j ≠ 2 by omega,show j ≠ 3 by omega,show j ≠ 4 by omega,
      show j ≠ 5 by omega]

def switch : Cmd :=
  .seq (.op (.add 10 20 2))
  (.seq (.op (.add 20 21 2))
  (.seq (.op (.add 21 10 2))
  (.seq (.op (.add 5 5 5)) (.op (.sub 23 23 3)))))

theorem switch_eval (z : m 2 = 0) (o : m 3 = 1) (divisor : m 5 = D)
    (src : m 20 = a) (dst : m 21 = b) (rem : m 23 = ↑(r+1 : Nat))
    (regs : Addr H W 23) (ha : Addr H W a) (hb : Addr H W b)
    (dd : Data W (↑(D*2 : Nat))) (ctr : Data W (r : Int)) :
    ∃ t, Eval H W switch m t 5 ∧ t 5 = ↑(D*2 : Nat) ∧ t 20 = b ∧ t 21 = a ∧ t 23 = r ∧
      (∀ j, j ≠ 5 → j ≠ 10 → j ≠ 20 → j ≠ 21 → j ≠ 23 → t j = m j) := by
  have zero := regs.down (j:=2) (by decide)
  have tmp := regs.down (j:=10) (by decide)
  have left := regs.down (j:=20) (by decide)
  have right := regs.down (j:=21) (by decide)
  have step := regs.down (j:=5) (by decide)
  let t₁ := write m 10 a
  let t₂ := write t₁ 20 b
  let t₃ := write t₂ 21 a
  let t₄ := write t₃ 5 (D*2 : Nat)
  have e₁ := Eval.binary .add (m:=m) tmp left zero ha.data (by simp [Bin.apply,src,z])
  have e₂ := Eval.binary .add (m:=t₁) left right zero hb.data
    (by simp [Bin.apply,t₁,write,dst,z])
  have e₃ := Eval.binary .add (m:=t₂) right tmp zero ha.data
    (by simp [Bin.apply,t₂,t₁,write,z])
  have e₄ := Eval.binary .add (m:=t₃) step step step dd
    (by simp [Bin.apply,t₃,t₂,t₁,write,divisor,Nat.mul_two])
  have e₅ := Eval.binary .sub (m:=t₄) regs regs (regs.down (j:=3) (by decide)) ctr
    (by simp [Bin.apply,t₄,t₃,t₂,t₁,write,rem,o])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅))),?_,?_,?_,write_same ..,?_⟩
  · simp [t₄,write]
  · simp [t₄,t₃,t₂,write]
  · simp [t₄,t₃,write]
  · intro j h₁ h₂ h₃ h₄ h₅
    simp [t₄,t₃,t₂,t₁,write,h₁,h₂,h₃,h₄,h₅]

end MSSC.RAM.Flow.OrderK
