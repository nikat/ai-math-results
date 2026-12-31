import MSSC.FlowStep

/-! Place each computed key next to its signed payload, preserving
the remaining input records. The final header points the radix sort
at the start of the resulting packed array. -/
namespace MSSC.RAM.Flow.OrderK

variable {r a b c k K H W : Nat} {val : Int} {m : Mem}

def storePair : Cmd :=
  .seq (.op (.store 20 15))
  (.seq (.op (.add 20 20 3))
  (.seq (.op (.store 20 12))
  (.seq (.op (.add 20 20 3))
        (.op (.sub 23 23 3)))))

theorem store_eval (dst : m 20 = b) (key : m 15 = K) (payload : m 12 = val)
    (rem : m 23 = ↑(r+1 : Nat)) (one : m 3 = 1)
    (lo : 80 ≤ b) (last : Addr H W (b+2*(r+1))) (bound : Data W (K : Int))
    (weight : Data W val) :
    ∃ t, Eval H W storePair m t 5 ∧ t b = K ∧ t (b+1) = val ∧
      t 20 = ↑(b+2 : Nat) ∧ t 23 = r ∧
      (∀ j, j ≠ 20 → j ≠ 23 → j ≠ b → j ≠ b+1 → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 23) : Addr H W j := last.down (by omega)
  have r₂₀ := reg 20 (by decide)
  have r₂₃ := reg 23 (by decide)
  have r₃ := reg 3 (by decide)
  have next : Addr H W (b+1) := last.down (by omega)
  let u := write m b K
  let v := write u 20 (b+1 : Nat)
  let x := write v (b+1) val
  let y := write x 20 (b+2 : Nat)
  have e₁ := Eval.store r₂₀ (reg 15 (by decide)) (last.down (by omega)) bound dst key
  have e₂ := Eval.binary .add (m:=u) r₂₀ r₂₀ r₃ next.data
    (by simp [Bin.apply,u,write,show 20 ≠ b by omega,show 3 ≠ b by omega,dst,one])
  have e₃ := Eval.store (m:=v) r₂₀ (reg 12 (by decide)) next weight (write_same ..)
    (by simp [v,u,write,show 12 ≠ b by omega,payload])
  have e₄ := Eval.binary .add (m:=x) r₂₀ r₂₀ r₃ (last.down (j:=b+2) (by omega)).data
    (by simp [Bin.apply,x,v,u,write,show 20 ≠ b+1 by omega,show 3 ≠ b+1 by omega,
      show 3 ≠ b by omega,one] <;> omega)
  have e₅ := Eval.binary .sub (m:=y) r₂₃ r₂₃ r₃ (last.down (j:=r) (by omega)).data
    (by simp [Bin.apply,y,x,v,u,write,show 23 ≠ b+1 by omega,show 3 ≠ b+1 by omega,
      show 23 ≠ b by omega,show 3 ≠ b by omega,rem,one])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅))),?_,?_,?_,write_same ..,?_⟩
  · simp [y,x,v,u,write,show b ≠ 23 by omega,show b ≠ 20 by omega]
  · simp [y,x,write,show b+1 ≠ 23 by omega,show b+1 ≠ 20 by omega]
  · simp [y,write]
  · intro j h₁ h₂ h₃ h₄
    simp [y,x,v,u,write,h₁,h₂,h₃,h₄]

def packStart : Cmd :=
  .seq (.op (.literal 2 0))
  (.seq (.op (.literal 3 1))
  (.seq (.op (.add 22 28 2))
  (.seq (.op (.add 20 29 2))
        (.op (.add 23 30 2)))))

theorem packStart_eval (src : m 28 = a) (dst : m 29 = b) (len : m 30 = r)
    (regs : Addr H W 46) (ha : Addr H W a) (hb : Addr H W b) (hr : Addr H W r) :
    ∃ t, Eval H W packStart m t 5 ∧ t 2 = 0 ∧ t 3 = 1 ∧ t 22 = a ∧ t 20 = b ∧ t 23 = r ∧
      (∀ j, j ≠ 2 → j ≠ 3 → j ≠ 20 → j ≠ 22 → j ≠ 23 → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 46) : Addr H W j := regs.down hj
  have r₂ := reg 2 (by decide)
  let u := write m 2 0
  let v := write u 3 1
  let x := write v 22 a
  let y := write x 20 b
  have e₁ : Eval H W (.op (.literal 2 0)) m u 1 :=
    .op (.literal r₂ (reg 0 (by decide)).data)
  have e₂ : Eval H W (.op (.literal 3 1)) u v 1 :=
    .op (.literal (reg 3 (by decide)) (reg 1 (by decide)).data)
  have e₃ := Eval.binary .add (m:=v) (reg 22 (by decide)) (reg 28 (by decide)) r₂ ha.data
    (by simp [Bin.apply,v,u,write,src])
  have e₄ := Eval.binary .add (m:=x) (reg 20 (by decide)) (reg 29 (by decide)) r₂ hb.data
    (by simp [Bin.apply,x,v,u,write,dst])
  have e₅ := Eval.binary .add (m:=y) (reg 23 (by decide)) (reg 30 (by decide)) r₂ hr.data
    (by simp [Bin.apply,y,x,v,u,write,len])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅))),?_,?_,?_,?_,write_same ..,?_⟩
  · simp [y,x,v,u,write]
  · simp [y,x,v,write]
  · simp [y,x,write]
  · simp [y,write]
  · intro j h₁ h₂ h₃ h₄ h₅
    simp [y,x,v,u,write,h₁,h₂,h₃,h₄,h₅]

def packEnd : Cmd :=
  .seq (.op (.add 20 29 2))
  (.seq (.op (.add 21 31 2))
  (.seq (.op (.add 22 30 2))
        (.op (.add 23 32 2))))

theorem packEnd_eval (dst : m 29 = b) (len : m 30 = r) (aux : m 31 = c)
    (digits : m 32 = k) (zero : m 2 = 0) (regs : Addr H W 46)
    (hb : Addr H W b) (hc : Addr H W c) (hr : Addr H W r) (hk : Data W (k : Int)) :
    ∃ t, Eval H W packEnd m t 4 ∧ t 20 = b ∧ t 21 = c ∧ t 22 = r ∧ t 23 = k ∧
      (∀ j, j < 20 ∨ 23 < j → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 46) : Addr H W j := regs.down hj
  have r₂ := reg 2 (by decide)
  let u := write m 20 b
  let v := write u 21 c
  let x := write v 22 r
  have e₁ := Eval.binary .add (m:=m) (reg 20 (by decide)) (reg 29 (by decide)) r₂ hb.data
    (by simp [Bin.apply,dst,zero])
  have e₂ := Eval.binary .add (m:=u) (reg 21 (by decide)) (reg 31 (by decide)) r₂ hc.data
    (by simp [Bin.apply,u,write,aux,zero])
  have e₃ := Eval.binary .add (m:=v) (reg 22 (by decide)) (reg 30 (by decide)) r₂ hr.data
    (by simp [Bin.apply,v,u,write,len,zero])
  have e₄ := Eval.binary .add (m:=x) (reg 23 (by decide)) (reg 32 (by decide)) r₂ hk
    (by simp [Bin.apply,x,v,u,write,digits,zero])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq e₄)),?_,?_,?_,write_same ..,?_⟩
  · simp [x,v,u,write]
  · simp [x,v,write]
  · simp [x,write]
  · intro j h
    simp [x,v,u,write,show j ≠ 23 by omega,show j ≠ 22 by omega,
      show j ≠ 21 by omega,show j ≠ 20 by omega]

end MSSC.RAM.Flow.OrderK
