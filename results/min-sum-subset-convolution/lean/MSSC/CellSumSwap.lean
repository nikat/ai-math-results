import MSSC.CellSumLocate

/-! Save the caller's digit count and modulus, then switch to the
structural join with modulus one. The saved values survive the join. -/
namespace MSSC.RAM.Flow.CellSumK

variable {H W : Nat} {m : Mem}

def saveJoin : Cmd :=
  .seq (.op (.add 44 32 2))
  (.seq (.op (.add 45 46 2))
  (.seq (.op (.add 32 31 2))
        (.op (.add 46 3 2))))

theorem saveJoin_eval (zero : m 2 = 0) (one : m 3 = 1) (regs : Addr H W 79)
    (digits : Data W (m 32)) (modulus : Data W (m 46)) (width : Data W (m 31)) :
    ∃ t, Eval H W saveJoin m t 4 ∧ t 44 = m 32 ∧ t 45 = m 46 ∧ t 32 = m 31 ∧ t 46 = 1 ∧
      (∀ j, j ≠ 44 → j ≠ 45 → j ≠ 32 → j ≠ 46 → t j = m j) := by
  have r₂ := regs.down (j:=2) (by decide)
  have r₃₂ := regs.down (j:=32) (by decide)
  have r₄₆ := regs.down (j:=46) (by decide)
  let s₁ := write m 44 (m 32)
  let s₂ := write s₁ 45 (m 46)
  let s₃ := write s₂ 32 (m 31)
  have e₁ := Eval.binary .add (m:=m) (regs.down (j:=44) (by decide)) r₃₂ r₂ digits
    (by simp [Bin.apply,zero])
  have e₂ := Eval.binary .add (m:=s₁) (regs.down (j:=45) (by decide)) r₄₆ r₂ modulus
    (by simp [Bin.apply,s₁,write,zero])
  have e₃ := Eval.binary .add (m:=s₂) r₃₂ (regs.down (j:=31) (by decide)) r₂ width
    (by simp [Bin.apply,s₂,s₁,write,zero])
  have e₄ := Eval.binary .add (m:=s₃) r₄₆ (regs.down (j:=3) (by decide)) r₂
    (show Data W 1 from (regs.down (j:=1) (by decide)).data)
    (by simp [Bin.apply,s₃,s₂,s₁,write,zero,one])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq e₄)),?_,?_,?_,write_same ..,?_⟩
  · simp [s₃,s₂,s₁,write]
  · simp [s₃,s₂,write]
  · simp [s₃,write]
  · intro j a b c d
    simp [s₃,s₂,s₁,write,a,b,c,d]

def restoreJoin : Cmd := .seq (.op (.add 32 44 2)) (.op (.add 46 45 2))

theorem restoreJoin_eval (zero : m 2 = 0) (_one : m 3 = 1) (regs : Addr H W 79)
    (digits : Data W (m 44)) (modulus : Data W (m 45)) :
    ∃ t, Eval H W restoreJoin m t 2 ∧ t 32 = m 44 ∧ t 46 = m 45 ∧
      (∀ j, j ≠ 32 → j ≠ 46 → t j = m j) := by
  have r₂ := regs.down (j:=2) (by decide)
  let s := write m 32 (m 44)
  have e₁ := Eval.binary .add (m:=m) (regs.down (j:=32) (by decide))
    (regs.down (j:=44) (by decide)) r₂ digits (by simp [Bin.apply,zero])
  have e₂ := Eval.binary .add (m:=s) (regs.down (j:=46) (by decide))
    (regs.down (j:=45) (by decide)) r₂ modulus (by simp [Bin.apply,s,write,zero])
  exact ⟨_,e₁.seq e₂,by simp [s,write],write_same ..,fun j a b => by simp [s,write,a,b]⟩

end MSSC.RAM.Flow.CellSumK
