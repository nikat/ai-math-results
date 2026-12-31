import MSSC.FlowStep

/-! Reload the denominator, cap multiplier and genuine capacity
before processing a candidate. The candidate modulus is the product
of the previous modulus and the current trial multiplier. -/
namespace MSSC.RAM.Flow.ScoreK

variable {H W d Q p D A G : Nat} {m : Mem}

def beginTrial : Cmd :=
  .seq (.op (.literal 11 4))
  (.seq (.op (.sub 11 49 11))
  (.seq (.op (.load 63 11))
  (.seq (.op (.sub 11 11 3))
  (.seq (.op (.load 62 11))
  (.seq (.op (.sub 11 11 3))
  (.seq (.op (.load 55 11))
  (.seq (.op (.mul 46 60 51))
        (.op (.add 54 2 2)))))))))

theorem beginTrial_eval (zero : m 2 = 0) (one : m 3 = 1) (base : m 49 = d)
    (modulus : m 60 = Q) (trial : m 51 = p) (den : m (d-4) = D) (allow : m (d-5) = A)
    (cap : m (d-6) = G) (far : Addr H W d) (lo : 100 ≤ d)
    (hd : Data W (D : Int)) (ha : Data W (A : Int)) (hg : Data W (G : Int))
    (prod : Data W ↑(Q*p : Nat)) :
    ∃ t, Eval H W beginTrial m t 9 ∧ t 63 = D ∧ t 62 = A ∧ t 55 = G ∧
      t 46 = ↑(Q*p : Nat) ∧ t 54 = 0 ∧
      (∀ j, (j < 11 ∨ 15 < j) → j ≠ 63 → j ≠ 62 → j ≠ 55 → j ≠ 46 → j ≠ 54 → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 63) : Addr H W j := far.down (by omega)
  have r₂ := reg 2 (by decide)
  have r₃ := reg 3 (by decide)
  have r₁₁ := reg 11 (by decide)
  have d₄ := far.down (j:=d-4) (by omega)
  have d₅ := far.down (j:=d-5) (by omega)
  have d₆ := far.down (j:=d-6) (by omega)
  let t₁ := write m 11 4
  let t₂ := write t₁ 11 (d-4 : Nat)
  let t₃ := write t₂ 63 D
  let t₄ := write t₃ 11 (d-5 : Nat)
  let t₅ := write t₄ 62 A
  let t₆ := write t₅ 11 (d-6 : Nat)
  let t₇ := write t₆ 55 G
  let t₈ := write t₇ 46 (Q*p : Nat)
  have e₁ : Eval H W (.op (.literal 11 4)) m t₁ 1 :=
    .op (.literal r₁₁ (reg 4 (by decide)).data)
  have e₂ := Eval.binary .sub (m:=t₁) r₁₁ (reg 49 (by decide)) r₁₁ d₄.data
    (by simp [Bin.apply,t₁,write,base] <;> omega)
  have e₃ := Eval.load (m:=t₂) (reg 63 (by decide)) r₁₁ d₄ hd (write_same ..)
    (by simp [t₂,t₁,write,show d-4 ≠ 11 by omega,den])
  have e₄ := Eval.binary .sub (m:=t₃) r₁₁ r₁₁ r₃ d₅.data
    (by simp [Bin.apply,t₃,t₂,t₁,write,one] <;> omega)
  have e₅ := Eval.load (m:=t₄) (reg 62 (by decide)) r₁₁ d₅ ha (write_same ..)
    (by simp [t₄,t₃,t₂,t₁,write,show d-5 ≠ 11 by omega,show d-5 ≠ 63 by omega,allow])
  have e₆ := Eval.binary .sub (m:=t₅) r₁₁ r₁₁ r₃ d₆.data
    (by simp [Bin.apply,t₅,t₄,t₃,t₂,t₁,write,one] <;> omega)
  have e₇ := Eval.load (m:=t₆) (reg 55 (by decide)) r₁₁ d₆ hg (write_same ..)
    (by simp [t₆,t₅,t₄,t₃,t₂,t₁,write,show d-6 ≠ 11 by omega,show d-6 ≠ 63 by omega,
      show d-6 ≠ 62 by omega,cap])
  have e₈ := Eval.binary .mul (m:=t₇) (reg 46 (by decide)) (reg 60 (by decide))
    (reg 51 (by decide)) prod (by simp [Bin.apply,t₇,t₆,t₅,t₄,t₃,t₂,t₁,write,modulus,trial])
  have e₉ := Eval.binary .add (m:=t₈) (reg 54 (by decide)) r₂ r₂
    (show Data W 0 from (reg 0 (by decide)).data)
    (by simp [Bin.apply,t₈,t₇,t₆,t₅,t₄,t₃,t₂,t₁,write,zero])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq (e₈.seq e₉))))))),
    ?_,?_,?_,?_,write_same ..,?_⟩
  · simp [t₈,t₇,t₆,t₅,t₄,t₃,write]
  · simp [t₈,t₇,t₆,t₅,write]
  · simp [t₈,t₇,write]
  · simp [t₈,write]
  · intro j hj a b c e f
    simp [t₈,t₇,t₆,t₅,t₄,t₃,t₂,t₁,write,show j ≠ 11 by omega,a,b,c,e,f]

end MSSC.RAM.Flow.ScoreK
