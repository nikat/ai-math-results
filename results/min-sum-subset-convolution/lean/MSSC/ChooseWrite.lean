import MSSC.OrderState
import MSSC.FlowStep

/-! Store a decoded label. The optional second displacement lets both
sides of the join use the same two-cell layout. -/
namespace MSSC.RAM.Flow.QuotaK

def writeLabel (side : Bool) : Cmd :=
  .seq (.op (.add 15 4 18))
  (.seq (.op (.add 16 5 (if side then 18 else 2)))
  (.seq (.op (.store 23 15))
  (.seq (.op (.add 23 23 3))
  (.seq (.op (.store 23 16))
        (.op (.add 23 23 3))))))

theorem writeLabel_eval {H W A B v b : Nat} {m : Mem} (side : Bool)
    (zero : m 2 = 0) (one : m 3 = 1) (fst : m 4 = A) (snd : m 5 = B)
    (acc : m 18 = v) (ptr : m 23 = b) (lo : 80 ≤ b) (last : Addr H W (b+2))
    (d₁ : Data W ↑(A+v : Nat)) (d₂ : Data W ↑(B+(if side then v else 0) : Nat)) :
    ∃ t, Eval H W (writeLabel side) m t 6 ∧
      t b = ↑(A+v : Nat) ∧ t (b+1) = ↑(B+(if side then v else 0) : Nat) ∧
      t 23 = ↑(b+2 : Nat) ∧
      (∀ j, j ≠ 15 → j ≠ 16 → j ≠ 23 → j ≠ b → j ≠ b+1 → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 23) : Addr H W j := last.down (by omega)
  have r₃ := reg 3 (by decide)
  have r₁₅ := reg 15 (by decide)
  have r₁₆ := reg 16 (by decide)
  have r₂₃ := reg 23 (by decide)
  have next := last.down (j:=b+1) (by omega)
  let value := B+(if side then v else 0)
  let s₁ := write m 15 (A+v : Nat)
  let s₂ := write s₁ 16 value
  let s₃ := write s₂ b (A+v : Nat)
  let s₄ := write s₃ 23 (b+1 : Nat)
  let s₅ := write s₄ (b+1) value
  have e₁ := Eval.binary .add (m:=m) r₁₅ (reg 4 (by decide)) (reg 18 (by decide)) d₁
    (by simp [Bin.apply,fst,acc])
  have e₂ := Eval.binary .add (m:=s₁) r₁₆ (reg 5 (by decide))
    (reg (if side then 18 else 2) (by cases side <;> decide)) d₂
    (by cases side <;> simp [Bin.apply,s₁,write,snd,acc,zero])
  have e₃ := Eval.store (m:=s₂) r₂₃ r₁₅ (last.down (j:=b) (by omega)) d₁
    (by simp [s₂,s₁,write,ptr]) (by simp [s₂,s₁,write])
  have e₄ := Eval.binary .add (m:=s₃) r₂₃ r₂₃ r₃ next.data
    (by simp [Bin.apply,s₃,s₂,s₁,write,show 23 ≠ b by omega,show 3 ≠ b by omega,ptr,one])
  have e₅ := Eval.store (m:=s₄) r₂₃ r₁₆ next d₂ (write_same ..)
    (by simp [s₄,s₃,s₂,value,write,show 16 ≠ b by omega])
  have e₆ := Eval.binary .add (m:=s₅) r₂₃ r₂₃ r₃ last.data
    (by simp [Bin.apply,s₅,s₄,s₃,s₂,s₁,write,show 23 ≠ b+1 by omega,
      show 3 ≠ b+1 by omega,show 3 ≠ b by omega,one] <;> omega)
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq e₆)))),?_,?_,write_same ..,?_⟩
  · simp [s₅,s₄,s₃,write,show b ≠ 23 by omega]
  · simp [s₅,write,value,show b+1 ≠ 23 by omega]
  · intro j h₁ h₂ h₃ h₄ h₅
    simp [s₅,s₄,s₃,s₂,s₁,write,h₁,h₂,h₃,h₄,h₅]

end MSSC.RAM.Flow.QuotaK
