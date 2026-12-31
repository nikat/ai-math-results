import MSSC.FlowStep

/-! After appending all groups, recover the actual report count from
the difference of the cursors. Restore the cap for the next stage. -/
namespace MSSC.RAM.Flow.PayK

variable {H W d q C cap : Nat} {m : Mem}

def reset : Cmd :=
  .seq (.op (.sub 11 49 3))
  (.seq (.op (.load 38 11))
  (.seq (.op (.sub 39 55 38))
  (.seq (.op (.literal 11 2))
  (.seq (.op (.div 39 39 11))
  (.seq (.op (.literal 11 6))
  (.seq (.op (.sub 11 49 11))
        (.op (.load 55 11))))))))

theorem reset_eval (base : m 49 = d) (_zero : m 2 = 0) (one : m 3 = 1)
    (stop : m 55 = ↑(q+2*C : Nat)) (start : m (d-1) = q) (limit : m (d-6) = cap)
    (lo : 135 ≤ q) (sep : q+2*C ≤ d-6) (last : Addr H W d) (fit : Data W (cap : Int)) :
    ∃ t, Eval H W reset m t 8 ∧ t 38 = q ∧ t 39 = C ∧ t 55 = cap ∧
      (∀ j, j ≠ 11 → j ≠ 38 → j ≠ 39 → j ≠ 55 → t j = m j) := by
  have reg (i : Nat) (le : i ≤ 55) : Addr H W i := last.down (by omega)
  have r₁₁ := reg 11 (by decide)
  have r₃₈ := reg 38 (by decide)
  have r₃₉ := reg 39 (by decide)
  have r₄₉ := reg 49 (by decide)
  have r₅₅ := reg 55 (by decide)
  have ptr := last.down (j:=d-1) (by omega)
  have src := last.down (j:=d-6) (by omega)
  let s₁ := write m 11 (d-1 : Nat)
  let s₂ := write s₁ 38 q
  let s₃ := write s₂ 39 (2*C : Nat)
  let s₄ := write s₃ 11 2
  let s₅ := write s₄ 39 C
  let s₆ := write s₅ 11 6
  let s₇ := write s₆ 11 (d-6 : Nat)
  have e₁ := Eval.binary .sub (m:=m) r₁₁ r₄₉ (reg 3 (by decide)) ptr.data
    (by simp [Bin.apply,base,one]; omega)
  have e₂ := Eval.load (m:=s₁) r₃₈ r₁₁ ptr (last.down (j:=q) (by omega)).data
    (write_same ..) (by simp [s₁,write,show d-1 ≠ 11 by omega,start])
  have e₃ := Eval.binary .sub (m:=s₂) r₃₉ r₅₅ r₃₈ (last.down (j:=2*C) (by omega)).data
    (by simp [Bin.apply,s₂,s₁,write,stop] <;> omega)
  have e₄ : Eval H W (.op (.literal 11 2)) s₃ s₄ 1 :=
    .op (.literal r₁₁ (reg 2 (by decide)).data)
  have e₅ := Eval.binary .div (m:=s₄) r₃₉ r₃₉ r₁₁ (last.down (j:=C) (by omega)).data
    (by simp [Bin.apply,s₄,s₃,write] <;> omega)
  have e₆ : Eval H W (.op (.literal 11 6)) s₅ s₆ 1 :=
    .op (.literal r₁₁ (reg 6 (by decide)).data)
  have e₇ := Eval.binary .sub (m:=s₆) r₁₁ r₄₉ r₁₁ src.data
    (by simp [Bin.apply,s₆,s₅,s₄,s₃,s₂,s₁,write,base]; omega)
  have e₈ := Eval.load (m:=s₇) r₅₅ r₁₁ src fit (write_same ..)
    (by simp [s₇,s₆,s₅,s₄,s₃,s₂,s₁,write,show d-6 ≠ 11 by omega,show d-6 ≠ 38 by omega,
      show d-6 ≠ 39 by omega,limit])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq e₈)))))),?_,?_,write_same ..,?_⟩
  · simp [s₇,s₆,s₅,s₄,s₃,s₂,write]
  · simp [s₇,s₆,s₅,write]
  · intro j h₁ h₂ h₃ h₄
    simp [s₇,s₆,s₅,s₄,s₃,s₂,s₁,write,h₁,h₂,h₃,h₄]

end MSSC.RAM.Flow.PayK
