import MSSC.FlowStep

/-! Append a structural key, a signed residual and an occurrence tag
to the raw stream, then leave the cursor on the next free cell. -/
namespace MSSC.RAM.Flow.GatherK

def store : Cmd :=
  .seq (.op (.store 21 43))
  (.seq (.op (.add 21 21 3))
  (.seq (.op (.store 21 15))
  (.seq (.op (.add 21 21 3))
  (.seq (.op (.store 21 16))
        (.op (.add 21 21 3))))))

theorem store_eval {H W g b : Nat} {v d : Int} {m : Mem}
    (key : m 43 = g) (val : m 15 = v) (tag : m 16 = d) (ptr : m 21 = b) (one : m 3 = 1)
    (lo : 80 ≤ b) (last : Addr H W (b+3)) (dg : Data W (g : Int)) (dv : Data W v) (dd : Data W d) :
    ∃ t, Eval H W store m t 6 ∧ t b = g ∧ t (b+1) = v ∧ t (b+2) = d ∧
      t 21 = ↑(b+3 : Nat) ∧ (∀ j, j ≠ 21 → j ≠ b → j ≠ b+1 → j ≠ b+2 → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 43) : Addr H W j := last.down (by omega)
  have inc := reg 3 (by decide)
  have cur := reg 21 (by decide)
  have a₁ := last.down (j:=b+1) (by omega)
  have a₂ := last.down (j:=b+2) (by omega)
  let s₁ := write m b g
  let s₂ := write s₁ 21 (b+1 : Nat)
  let s₃ := write s₂ (b+1) v
  let s₄ := write s₃ 21 (b+2 : Nat)
  let s₅ := write s₄ (b+2) d
  have e₁ := Eval.store cur (reg 43 (by decide)) (last.down (by omega)) dg ptr key
  have e₂ := Eval.binary .add (m:=s₁) cur cur inc a₁.data
    (by simp [Bin.apply,s₁,write,show 21 ≠ b by omega,show 3 ≠ b by omega,ptr,one])
  have e₃ := Eval.store (m:=s₂) cur (reg 15 (by decide)) a₁ dv (write_same ..)
    (by simp [s₂,s₁,write,show 15 ≠ b by omega,val])
  have e₄ := Eval.binary .add (m:=s₃) cur cur inc a₂.data
    (by simp [Bin.apply,s₃,s₂,s₁,write,show 21 ≠ b+1 by omega,show 3 ≠ b+1 by omega,
      show 3 ≠ b by omega,one] <;> omega)
  have e₅ := Eval.store (m:=s₄) cur (reg 16 (by decide)) a₂ dd (write_same ..)
    (by simp [s₄,s₃,s₂,s₁,write,show 16 ≠ b+1 by omega,show 16 ≠ b by omega,tag])
  have e₆ := Eval.binary .add (m:=s₅) cur cur inc last.data
    (by simp [Bin.apply,s₅,s₄,s₃,s₂,s₁,write,show 21 ≠ b+2 by omega,
      show 3 ≠ b+2 by omega,show 3 ≠ b+1 by omega,show 3 ≠ b by omega,one] <;> omega)
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq e₆)))),?_,?_,?_,write_same ..,?_⟩
  · simp [s₅,s₄,s₃,s₂,s₁,write,show b ≠ 21 by omega]
  · simp [s₅,s₄,s₃,write,show b+1 ≠ 21 by omega]
  · simp [s₅,write,show b+2 ≠ 21 by omega]
  · intro j h₁ h₂ h₃ h₄
    simp [s₅,s₄,s₃,s₂,s₁,write,h₁,h₂,h₃,h₄]

end MSSC.RAM.Flow.GatherK
