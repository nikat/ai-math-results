import MSSC.FlowStep

/-! Pass the generated mask table to the address loop by writing
its length and initial cursor before the common source. -/
namespace MSSC.RAM.Flow.ShiftK

variable {H W d b N : Nat} {m : Mem}

def header : Cmd :=
  .seq (.op (.literal 11 3))
  (.seq (.op (.sub 12 49 11))
  (.seq (.op (.store 12 26))
  (.seq (.op (.literal 11 2))
  (.seq (.op (.sub 12 49 11)) (.op (.store 12 28))))))

theorem header_eval (ptr : m 49 = d) (base : m 28 = b) (len : m 26 = N)
    (lo : 135 ≤ d) (sep : b+N ≤ d-3) (last : Addr H W d) :
    ∃ t, Eval H W header m t 6 ∧ t (d-3) = N ∧ t (d-2) = b ∧
      (∀ j, (j < 11 ∨ 15 < j) → j ≠ d-3 → j ≠ d-2 → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 49) : Addr H W j := last.down (by omega)
  have r₁₁ := reg 11 (by decide)
  have r₁₂ := reg 12 (by decide)
  have r₄₉ := reg 49 (by decide)
  have count := last.down (j:=d-3) (by omega)
  have cursor := last.down (j:=d-2) (by omega)
  let t₁ := write m 11 3
  let t₂ := write t₁ 12 (d-3 : Nat)
  let t₃ := write t₂ (d-3) N
  let t₄ := write t₃ 11 2
  let t₅ := write t₄ 12 (d-2 : Nat)
  have e₁ : Eval H W (.op (.literal 11 3)) m t₁ 1 := .op (.literal r₁₁ (reg 3 (by decide)).data)
  have e₂ := Eval.binary .sub (m:=t₁) r₁₂ r₄₉ r₁₁ count.data
    (by simp [Bin.apply,t₁,write,ptr]; omega)
  have e₃ := Eval.store (m:=t₂) r₁₂ (reg 26 (by decide)) count
    (last.down (j:=N) (by omega)).data (write_same ..) (by simp [t₂,t₁,write,len])
  have e₄ : Eval H W (.op (.literal 11 2)) t₃ t₄ 1 := .op (.literal r₁₁ (reg 2 (by decide)).data)
  have e₅ := Eval.binary .sub (m:=t₄) r₁₂ r₄₉ r₁₁ cursor.data
    (by simp [Bin.apply,t₄,t₃,t₂,t₁,write,show 49 ≠ d-3 by omega,ptr]; omega)
  have e₆ := Eval.store (m:=t₅) r₁₂ (reg 28 (by decide)) cursor
    (last.down (j:=b) (by omega)).data (write_same ..)
    (by simp [t₅,t₄,t₃,t₂,t₁,write,show 28 ≠ d-3 by omega,base])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq e₆)))),?_,write_same ..,?_⟩
  · simp [t₅,t₄,t₃,write,show d-3 ≠ d-2 by omega,show d-3 ≠ 11 by omega,
      show d-3 ≠ 12 by omega]
  · intro j hj hn hb
    simp [t₅,t₄,t₃,t₂,t₁,write,hn,hb,show j ≠ 11 by omega,show j ≠ 12 by omega]

end MSSC.RAM.Flow.ShiftK
