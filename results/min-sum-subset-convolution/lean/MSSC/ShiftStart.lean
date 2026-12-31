import MSSC.FlowStep

/-! The three cells before the common source hold the remaining
mask count, the cursor into the mask list and the accumulated total. -/
namespace MSSC.RAM.Flow.ShiftK

variable {H W d N a M : Nat} {m : Mem}

def init : Cmd :=
  .seq (.op (.literal 2 0))
  (.seq (.op (.literal 3 1))
  (.seq (.op (.literal 11 3))
  (.seq (.op (.sub 12 49 11))
  (.seq (.op (.load 16 12))
  (.seq (.op (.sub 13 49 3))
  (.seq (.op (.store 13 2)) (.op (.literal 27 0))))))))

theorem init_eval (ptr : m 49 = d) (count : m (d-3) = N) (lo : 135 ≤ d)
    (last : Addr H W d) (fit : Data W (N : Int)) :
    ∃ t, Eval H W init m t 8 ∧ t 2 = 0 ∧ t 3 = 1 ∧ t 16 = N ∧ t (d-1) = 0 ∧ t 27 = 0 ∧
      (∀ j, j ≠ 2 → j ≠ 3 → (j < 11 ∨ 15 < j) → j ≠ 16 → j ≠ 27 → j ≠ d-1 → t j = m j) := by
  have reg (i : Nat) (hi : i ≤ 49) : Addr H W i := last.down (by omega)
  have r₂ := reg 2 (by decide)
  have r₃ := reg 3 (by decide)
  have r₁₁ := reg 11 (by decide)
  have r₁₂ := reg 12 (by decide)
  have r₁₃ := reg 13 (by decide)
  have r₄₉ := reg 49 (by decide)
  have src := last.down (j:=d-3) (by omega)
  have dst := last.down (j:=d-1) (by omega)
  have zero := (reg 0 (by decide)).data
  let t₁ := write m 2 0
  let t₂ := write t₁ 3 1
  let t₃ := write t₂ 11 3
  let t₄ := write t₃ 12 (d-3 : Nat)
  let t₅ := write t₄ 16 N
  let t₆ := write t₅ 13 (d-1 : Nat)
  let t₇ := write t₆ (d-1) 0
  have e₁ : Eval H W (.op (.literal 2 0)) m t₁ 1 := .op (.literal r₂ zero)
  have e₂ : Eval H W (.op (.literal 3 1)) t₁ t₂ 1 :=
    .op (.literal r₃ (reg 1 (by decide)).data)
  have e₃ : Eval H W (.op (.literal 11 3)) t₂ t₃ 1 := .op (.literal r₁₁ r₃.data)
  have e₄ := Eval.binary .sub (m:=t₃) r₁₂ r₄₉ r₁₁ src.data
    (by simp [Bin.apply,t₃,t₂,t₁,write,ptr]; omega)
  have read : t₄ (d-3) = N := by
    simp [t₄,t₃,t₂,t₁,write,show d-3 ≠ 2 by omega,show d-3 ≠ 3 by omega,
      show d-3 ≠ 11 by omega,show d-3 ≠ 12 by omega,count]
  have e₅ := Eval.load (m:=t₄) (reg 16 (by decide)) r₁₂ src fit (write_same ..) read
  have e₆ := Eval.binary .sub (m:=t₅) r₁₃ r₄₉ r₃ dst.data
    (by simp [Bin.apply,t₅,t₄,t₃,t₂,t₁,write,ptr]; omega)
  have e₇ := Eval.store (m:=t₆) r₁₃ r₂ dst zero (write_same ..)
    (by simp [t₆,t₅,t₄,t₃,t₂,t₁,write])
  have e₈ : Eval H W (.op (.literal 27 0)) t₇ (write t₇ 27 0) 1 :=
    .op (.literal (reg 27 (by decide)) zero)
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq e₈)))))),
    ?_,?_,?_,?_,write_same ..,?_⟩
  · simp [t₇,t₆,t₅,t₄,t₃,t₂,t₁,write,show 2 ≠ d-1 by omega]
  · simp [t₇,t₆,t₅,t₄,t₃,t₂,write,show 3 ≠ d-1 by omega]
  · simp [t₇,t₆,t₅,write,show 16 ≠ d-1 by omega]
  · simp [t₇,write,show d-1 ≠ 27 by omega]
  · intro j h₂ h₃ hj h₁₆ h₂₇ off
    simp [t₇,t₆,t₅,t₄,t₃,t₂,t₁,write,h₂,h₃,h₁₆,h₂₇,off,
      show j ≠ 11 by omega,show j ≠ 12 by omega,show j ≠ 13 by omega]

def readMask : Cmd :=
  .seq (.op (.sub 11 49 3))
  (.seq (.op (.sub 11 11 3))
  (.seq (.op (.load 12 11))
  (.seq (.op (.load 13 12)) (.op (.store 49 13)))))

theorem readMask_eval (ptr : m 49 = d) (one : m 3 = 1) (cursor : m (d-2) = a)
    (read : m a = M) (lo : 100 ≤ a) (hi : a < d-3) (last : Addr H W d)
    (fit : Data W (M : Int)) :
    ∃ t, Eval H W readMask m t 5 ∧ t d = M ∧
      (∀ j, (j < 11 ∨ 15 < j) → j ≠ d → t j = m j) := by
  have reg (i : Nat) (hi : i ≤ 49) : Addr H W i := last.down (by omega)
  have r₃ := reg 3 (by decide)
  have r₁₁ := reg 11 (by decide)
  have r₁₂ := reg 12 (by decide)
  have r₁₃ := reg 13 (by decide)
  have r₄₉ := reg 49 (by decide)
  have mid := last.down (j:=d-1) (by omega)
  have slot := last.down (j:=d-2) (by omega)
  have src := last.down (j:=a) (by omega)
  let t₁ := write m 11 (d-1 : Nat)
  let t₂ := write t₁ 11 (d-2 : Nat)
  let t₃ := write t₂ 12 a
  let t₄ := write t₃ 13 M
  have e₁ := Eval.binary .sub (m:=m) r₁₁ r₄₉ r₃ mid.data
    (by simp [Bin.apply,ptr,one]; omega)
  have e₂ := Eval.binary .sub (m:=t₁) r₁₁ r₁₁ r₃ slot.data
    (by simp [Bin.apply,t₁,write,one]; omega)
  have e₃ := Eval.load (m:=t₂) r₁₂ r₁₁ slot src.data (write_same ..)
    (by simp [t₂,t₁,write,show d-2 ≠ 11 by omega,cursor])
  have e₄ := Eval.load (m:=t₃) r₁₃ r₁₂ src fit (write_same ..)
    (by simp [t₃,t₂,t₁,write,show a ≠ 11 by omega,show a ≠ 12 by omega,read])
  have e₅ := Eval.store (m:=t₄) r₄₉ r₁₃ last fit
    (by simp [t₄,t₃,t₂,t₁,write,ptr]) (write_same ..)
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅))),write_same ..,?_⟩
  intro j hj off
  simp [t₄,t₃,t₂,t₁,write,off,show j ≠ 11 by omega,show j ≠ 12 by omega,show j ≠ 13 by omega]

end MSSC.RAM.Flow.ShiftK
