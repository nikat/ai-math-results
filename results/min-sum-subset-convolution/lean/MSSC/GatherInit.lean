import MSSC.FlowStep

/-! Set up the two label streams. Register 21 advances across both
streams. Register 30 retains their combined record count. -/
namespace MSSC.RAM.Flow.GatherK

variable {H W a b L R : Nat} {m : Mem}

def init : Cmd :=
  .seq (.op (.literal 2 0))
  (.seq (.op (.literal 3 1))
  (.seq (.op (.add 20 44 2))
  (.seq (.op (.add 22 45 2))
  (.seq (.op (.add 21 28 2))
        (.op (.add 30 45 48))))))

theorem init_eval (src : m 44 = a) (left : m 45 = L) (dst : m 28 = b)
    (right : m 48 = R) (regs : Addr H W 48)
    (ha : Addr H W a) (hb : Addr H W b) (total : Addr H W (L+R)) :
    ∃ t, Eval H W init m t 6 ∧ t 2 = 0 ∧ t 3 = 1 ∧ t 20 = a ∧ t 22 = L ∧
      t 21 = b ∧ t 30 = ↑(L+R : Nat) ∧
      (∀ j, j ≠ 2 → j ≠ 3 → j ≠ 20 → j ≠ 22 → j ≠ 21 → j ≠ 30 → t j = m j) := by
  have reg (i : Nat) (hi : i ≤ 48) : Addr H W i := regs.down hi
  have r₂ := reg 2 (by decide)
  have r₄₅ := reg 45 (by decide)
  let t₁ := write m 2 0
  let t₂ := write t₁ 3 1
  let t₃ := write t₂ 20 a
  let t₄ := write t₃ 22 L
  let t₅ := write t₄ 21 b
  have e₁ : Eval H W (.op (.literal 2 0)) m t₁ 1 :=
    .op (.literal r₂ (reg 0 (by decide)).data)
  have e₂ : Eval H W (.op (.literal 3 1)) t₁ t₂ 1 :=
    .op (.literal (reg 3 (by decide)) (reg 1 (by decide)).data)
  have e₃ := Eval.binary .add (m:=t₂) (reg 20 (by decide)) (reg 44 (by decide)) r₂ ha.data
    (by simp [Bin.apply,t₂,t₁,write,src])
  have e₄ := Eval.binary .add (m:=t₃) (reg 22 (by decide)) r₄₅ r₂
    (total.down (j:=L) (by omega)).data (by simp [Bin.apply,t₃,t₂,t₁,write,left])
  have e₅ := Eval.binary .add (m:=t₄) (reg 21 (by decide)) (reg 28 (by decide)) r₂ hb.data
    (by simp [Bin.apply,t₄,t₃,t₂,t₁,write,dst])
  have e₆ := Eval.binary .add (m:=t₅) (reg 30 (by decide)) r₄₅ regs total.data
    (by simp [Bin.apply,t₅,t₄,t₃,t₂,t₁,write,left,right])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq e₆)))),?_,?_,?_,?_,?_,write_same ..,?_⟩
  · simp [t₅,t₄,t₃,t₂,t₁,write]
  · simp [t₅,t₄,t₃,t₂,write]
  · simp [t₅,t₄,t₃,write]
  · simp [t₅,t₄,write]
  · simp [t₅,write]
  · intro j h₁ h₂ h₃ h₄ h₅ h₆
    simp [t₅,t₄,t₃,t₂,t₁,write,h₁,h₂,h₃,h₄,h₅,h₆]

def switch : Cmd := .seq (.op (.add 20 47 2)) (.op (.add 22 48 2))

theorem switch_eval (zero : m 2 = 0) (src : m 47 = a) (right : m 48 = R)
    (regs : Addr H W 48) (ha : Addr H W a) (hr : Addr H W R) :
    ∃ t, Eval H W switch m t 2 ∧ t 20 = a ∧ t 22 = R ∧
      (∀ j, j ≠ 20 → j ≠ 22 → t j = m j) := by
  have r₂ := regs.down (j:=2) (by decide)
  let t₁ := write m 20 a
  have e₁ := Eval.binary .add (m:=m) (regs.down (j:=20) (by decide))
    (regs.down (j:=47) (by decide)) r₂ ha.data (by simp [Bin.apply,src,zero])
  have e₂ := Eval.binary .add (m:=t₁) (regs.down (j:=22) (by decide))
    regs r₂ hr.data (by simp [Bin.apply,t₁,write,zero,right])
  refine ⟨_,e₁.seq e₂,by simp [t₁,write],write_same ..,?_⟩
  intro j h k
  simp [t₁,write,h,k]

end MSSC.RAM.Flow.GatherK
