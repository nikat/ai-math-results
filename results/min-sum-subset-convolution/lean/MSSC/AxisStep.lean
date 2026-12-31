import MSSC.FlowStep

/-! Read one table cell, scale and sign it, and add the current
mask offset. The signed source stride allows either traversal order. -/
namespace MSSC.RAM.Flow.AxisK

variable {H W a a' b r : Nat} {δ d σ M v L : Int} {m : Mem}

def body : Cmd :=
  .seq (.op (.load 14 4))
  (.seq (.op (.div 14 14 6))
  (.seq (.op (.mul 14 14 7))
  (.seq (.op (.add 14 14 13))
  (.seq (.op (.store 12 14))
  (.seq (.op (.add 4 4 5))
  (.seq (.op (.add 12 12 3))
  (.seq (.op (.sub 11 11 3)) (.op (.add 13 13 10)))))))))

theorem body_eval (ptr : m 4 = a) (step : m 5 = δ) (divisor : m 6 = d)
    (sign : m 7 = σ) (inc : m 10 = M) (rem : m 11 = ↑(r+1 : Nat))
    (out : m 12 = b) (offset : m 13 = v) (one : m 3 = 1) (src : m a = L)
    (lo : 80 ≤ b) (addr : Addr H W a) (dst : Addr H W (b+1))
    (next : (a : Int)+δ = a') (an : Addr H W a') (ar : Addr H W r)
    (dl : Data W L) (dq : Data W (L/d)) (ds : Data W (L/d*σ))
    (dt : Data W (L/d*σ+v)) (dv : Data W (v+M)) :
    ∃ t, Eval H W body m t 9 ∧ t b = L/d*σ+v ∧ t 4 = a' ∧
      t 12 = ↑(b+1 : Nat) ∧ t 11 = r ∧ t 13 = v+M ∧
      (∀ j, j ≠ 4 → j ≠ 11 → j ≠ 12 → j ≠ 13 → j ≠ 14 → j ≠ b → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 14) : Addr H W j := dst.down (by omega)
  have r₃ := reg 3 (by decide)
  have r₄ := reg 4 (by decide)
  have r₁₁ := reg 11 (by decide)
  have r₁₂ := reg 12 (by decide)
  have r₁₃ := reg 13 (by decide)
  have r₁₄ := reg 14 (by decide)
  let t₁ := write m 14 L
  let t₂ := write t₁ 14 (L/d)
  let t₃ := write t₂ 14 (L/d*σ)
  let t₄ := write t₃ 14 (L/d*σ+v)
  let t₅ := write t₄ b (L/d*σ+v)
  let t₆ := write t₅ 4 a'
  let t₇ := write t₆ 12 (b+1 : Nat)
  let t₈ := write t₇ 11 r
  have e₁ := Eval.load r₁₄ r₄ addr dl ptr src
  have e₂ := Eval.binary .div (m:=t₁) r₁₄ r₁₄ (reg 6 (by decide)) dq
    (by simp [Bin.apply,t₁,write,divisor])
  have e₃ := Eval.binary .mul (m:=t₂) r₁₄ r₁₄ (reg 7 (by decide)) ds
    (by simp [Bin.apply,t₂,t₁,write,sign])
  have e₄ := Eval.binary .add (m:=t₃) r₁₄ r₁₄ r₁₃ dt
    (by simp [Bin.apply,t₃,t₂,t₁,write,offset])
  have e₅ := Eval.store (m:=t₄) r₁₂ r₁₄ (dst.down (j:=b) (by omega)) dt
    (by simp [t₄,t₃,t₂,t₁,write,out]) (write_same ..)
  have save (j : Nat) (h : j ≠ 14) (hb : j ≠ b) : t₅ j = m j := by
    simp [t₅,t₄,t₃,t₂,t₁,write,h,hb]
  have regEq (j : Nat) (hj : j < 14) : t₅ j = m j := save _ (by omega) (by omega)
  have e₆ := Eval.binary .add (m:=t₅) r₄ r₄ (reg 5 (by decide)) an.data
    (by simp only [Bin.apply,regEq 4 (by decide),regEq 5 (by decide),ptr,step,next])
  have e₇ := Eval.binary .add (m:=t₆) r₁₂ r₁₂ r₃ dst.data
    (by simp [Bin.apply,t₆,write,regEq 12 (by decide),regEq 3 (by decide),out,one])
  have e₈ := Eval.binary .sub (m:=t₇) r₁₁ r₁₁ r₃ ar.data
    (by simp [Bin.apply,t₇,t₆,write,regEq 11 (by decide),regEq 3 (by decide),rem,one])
  have e₉ := Eval.binary .add (m:=t₈) r₁₃ r₁₃ (reg 10 (by decide)) dv
    (by simp [Bin.apply,t₈,t₇,t₆,write,regEq 13 (by decide),regEq 10 (by decide),offset,inc])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq (e₈.seq e₉))))))),
    ?_,?_,?_,?_,write_same ..,?_⟩
  · simp [t₈,t₇,t₆,t₅,write,show b ≠ 13 by omega,show b ≠ 11 by omega,
      show b ≠ 12 by omega,show b ≠ 4 by omega]
  · simp [t₈,t₇,t₆,write]
  · simp [t₈,t₇,write]
  · simp [t₈,write]
  · intro j h₄ h₁₁ h₁₂ h₁₃ h₁₄ hb
    simp [t₈,t₇,t₆,write,h₄,h₁₁,h₁₂,h₁₃,save j h₁₄ hb]

end MSSC.RAM.Flow.AxisK
