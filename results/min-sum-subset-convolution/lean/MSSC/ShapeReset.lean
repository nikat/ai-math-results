import MSSC.FlowStep

/-! Initialize the slice pass while retaining its input registers,
then copy a second saved parameter set into the active registers. -/
namespace MSSC.RAM.Flow.ShapeK

variable {H W a b N F C D : Nat} {m : Mem} {bad : Bool}

def reset : Cmd :=
  .seq (.op (.literal 2 0))
  (.seq (.op (.literal 3 1))
  (.seq (.op (.literal 10 2))
  (.seq (.op (.literal 7 0)) (.op (.add 24 26 2)))))

theorem reset_eval (count : m 26 = N) (regs : Addr H W 79) (size : Addr H W N) :
    ∃ t, Eval H W reset m t 5 ∧ t 2 = 0 ∧ t 3 = 1 ∧ t 10 = 2 ∧ t 7 = 0 ∧ t 24 = N ∧
      (∀ j, j ≠ 2 → j ≠ 3 → j ≠ 7 → j ≠ 10 → j ≠ 24 → t j = m j) := by
  let t₁ := write m 2 0
  let t₂ := write t₁ 3 1
  let t₃ := write t₂ 10 2
  let t₄ := write t₃ 7 0
  have e₁ : Eval H W (.op (.literal 2 0)) m t₁ 1 :=
    .op (.literal (regs.down (by decide)) (regs.down (j:=0) (by decide)).data)
  have e₂ : Eval H W (.op (.literal 3 1)) t₁ t₂ 1 :=
    .op (.literal (regs.down (by decide)) (regs.down (j:=1) (by decide)).data)
  have e₃ : Eval H W (.op (.literal 10 2)) t₂ t₃ 1 :=
    .op (.literal (regs.down (by decide)) (regs.down (j:=2) (by decide)).data)
  have e₄ : Eval H W (.op (.literal 7 0)) t₃ t₄ 1 :=
    .op (.literal (regs.down (by decide)) (regs.down (j:=0) (by decide)).data)
  have e₅ := Eval.binary .add (m:=t₄) (regs.down (j:=24) (by decide))
    (regs.down (j:=26) (by decide)) (regs.down (j:=2) (by decide)) size.data
    (by simp [Bin.apply,t₄,t₃,t₂,t₁,write,count])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅))),?_,?_,?_,?_,write_same ..,?_⟩
  · simp [t₄,t₃,t₂,t₁,write]
  · simp [t₄,t₃,t₂,write]
  · simp [t₄,t₃,write]
  · simp [t₄,write]
  · intro j h₂ h₃ h₇ h₁₀ h₂₄
    simp [t₄,t₃,t₂,t₁,write,h₂,h₃,h₇,h₁₀,h₂₄]

def retarget : Cmd :=
  .seq (.op (.add 21 33 2))
  (.seq (.op (.add 25 34 2))
  (.seq (.op (.add 26 35 2))
  (.seq (.op (.add 4 36 2))
  (.seq (.op (.add 5 37 2))
  (.seq (.op (.add 6 38 2)) (.op (.add 22 39 2)))))))

theorem retarget_eval (z : m 2 = 0) (src : m 33 = a) (dst : m 34 = b) (count : m 35 = N)
    (free : m 36 = F) (base : m 37 = C) (extra : m 38 = D)
    (flag : m 39 = if bad then 1 else 0)
    (regs : Addr H W 79) (ha : Addr H W a) (hb : Addr H W b) (size : Addr H W N)
    (hf : Addr H W F) (hc : Addr H W C) (hd : Addr H W D) :
    ∃ t, Eval H W retarget m t 7 ∧ t 21 = a ∧ t 25 = b ∧ t 26 = N ∧
      t 4 = F ∧ t 5 = C ∧ t 6 = D ∧ t 22 = (if bad then 1 else 0) ∧
      (∀ j, j ≠ 4 → j ≠ 5 → j ≠ 6 → j ≠ 21 → j ≠ 22 → j ≠ 25 → j ≠ 26 → t j = m j) := by
  have r₂ := regs.down (j:=2) (by decide)
  have fit : Data W (if bad then 1 else 0) := by
    cases bad
    · exact (regs.down (j:=0) (by decide)).data
    · exact (regs.down (j:=1) (by decide)).data
  let t₁ := write m 21 a
  let t₂ := write t₁ 25 b
  let t₃ := write t₂ 26 N
  let t₄ := write t₃ 4 F
  let t₅ := write t₄ 5 C
  let t₆ := write t₅ 6 D
  have e₁ := Eval.binary .add (m:=m) (regs.down (j:=21) (by decide))
    (regs.down (j:=33) (by decide)) r₂ ha.data (by simp [Bin.apply,src,z])
  have e₂ := Eval.binary .add (m:=t₁) (regs.down (j:=25) (by decide))
    (regs.down (j:=34) (by decide)) r₂ hb.data (by simp [Bin.apply,t₁,write,dst,z])
  have e₃ := Eval.binary .add (m:=t₂) (regs.down (j:=26) (by decide))
    (regs.down (j:=35) (by decide)) r₂ size.data (by simp [Bin.apply,t₂,t₁,write,count,z])
  have e₄ := Eval.binary .add (m:=t₃) (regs.down (j:=4) (by decide))
    (regs.down (j:=36) (by decide)) r₂ hf.data (by simp [Bin.apply,t₃,t₂,t₁,write,free,z])
  have e₅ := Eval.binary .add (m:=t₄) (regs.down (j:=5) (by decide))
    (regs.down (j:=37) (by decide)) r₂ hc.data (by simp [Bin.apply,t₄,t₃,t₂,t₁,write,base,z])
  have e₆ := Eval.binary .add (m:=t₅) (regs.down (j:=6) (by decide))
    (regs.down (j:=38) (by decide)) r₂ hd.data
    (by simp [Bin.apply,t₅,t₄,t₃,t₂,t₁,write,extra,z])
  have e₇ := Eval.binary .add (m:=t₆) (regs.down (j:=22) (by decide))
    (regs.down (j:=39) (by decide)) r₂ fit
    (by simp [Bin.apply,t₆,t₅,t₄,t₃,t₂,t₁,write,flag,z])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq e₇))))),
    ?_,?_,?_,?_,?_,?_,write_same ..,?_⟩
  · simp [t₆,t₅,t₄,t₃,t₂,t₁,write]
  · simp [t₆,t₅,t₄,t₃,t₂,write]
  · simp [t₆,t₅,t₄,t₃,write]
  · simp [t₆,t₅,t₄,write]
  · simp [t₆,t₅,write]
  · simp [t₆,write]
  · intro j h₄ h₅ h₆ h₂₁ h₂₂ h₂₅ h₂₆
    simp [t₆,t₅,t₄,t₃,t₂,t₁,write,h₄,h₅,h₆,h₂₁,h₂₂,h₂₅,h₂₆]

end MSSC.RAM.Flow.ShapeK
