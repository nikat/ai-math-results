import MSSC.FlowStep

/-! Set the bases of the three transformed tables and the bit count for
sorting a pair of subset labels together with its residue. -/
namespace MSSC.RAM.Flow.AxisK

def header : Cmd :=
  .seq (.op (.literal 4 132))
  (.seq (.op (.mul 40 4 15))
  (.seq (.op (.add 41 40 15))
  (.seq (.op (.add 42 41 15))
  (.seq (.op (.literal 32 8))
  (.seq (.op (.add 32 32 0))
  (.seq (.op (.add 32 32 0))
  (.seq (.op (.add 32 32 1)) (.op (.add 32 32 49)))))))))

theorem header_eval {n β k H W : Nat} {m : Mem}
    (len : m 15 = ↑(2^n : Nat)) (dim : m 0 = n) (bound : m 1 = β) (logQ : m 49 = k)
    (last : Addr H W (135*2^n)) (bits : n+(n+β+6)+2+k+4 ≤ W) :
    ∃ t, Eval H W header m t 9 ∧
      t 40 = ↑(132*2^n : Nat) ∧ t 41 = ↑(133*2^n : Nat) ∧
      t 42 = ↑(134*2^n : Nat) ∧ t 32 = ↑(n+(n+β+6)+2+k : Nat) ∧
      (∀ j, (j < 4 ∨ 7 < j) → j ≠ 32 → (j < 40 ∨ 42 < j) → t j = m j) := by
  have pos : 0 < 2^n := Nat.two_pow_pos n
  have reg : Addr H W 132 := last.down (by omega)
  have r₀ := reg.down (j:=0) (by decide)
  have r₁ := reg.down (j:=1) (by decide)
  have r₄ := reg.down (j:=4) (by decide)
  have r₁₅ := reg.down (j:=15) (by decide)
  have r₃₂ := reg.down (j:=32) (by decide)
  have r₄₀ := reg.down (j:=40) (by decide)
  have r₄₁ := reg.down (j:=41) (by decide)
  have r₄₂ := reg.down (j:=42) (by decide)
  have r₄₉ := reg.down (j:=49) (by decide)
  have fit : ∀ d : Nat, d ≤ n+(n+β+6)+2+k → Data W (d : Int) := fun d _ =>
    Nat.le_trans (Nat.add_le_add_right (Nat.log2_le_self d) 2) (by omega)
  let t₁ := write m 4 132
  let t₂ := write t₁ 40 (132*2^n : Nat)
  let t₃ := write t₂ 41 (133*2^n : Nat)
  let t₄ := write t₃ 42 (134*2^n : Nat)
  let t₅ := write t₄ 32 8
  let t₆ := write t₅ 32 (8+n : Nat)
  let t₇ := write t₆ 32 (8+n+n : Nat)
  let t₈ := write t₇ 32 (8+n+n+β : Nat)
  have e₁ : Eval H W (.op (.literal 4 132)) m t₁ 1 := .op (.literal r₄ reg.data)
  have e₂ := Eval.binary .mul (m:=t₁) r₄₀ r₄ r₁₅
    (last.down (j:=132*2^n) (by omega)).data (by simp [Bin.apply,t₁,write,len])
  have e₃ := Eval.binary .add (m:=t₂) r₄₁ r₄₀ r₁₅
    (last.down (j:=133*2^n) (by omega)).data (by
      simp [Bin.apply,t₂,t₁,write,len]; omega)
  have e₄ := Eval.binary .add (m:=t₃) r₄₂ r₄₁ r₁₅
    (last.down (j:=134*2^n) (by omega)).data (by
      simp [Bin.apply,t₃,t₂,t₁,write,len]; omega)
  have e₅ : Eval H W (.op (.literal 32 8)) t₄ t₅ 1 :=
    .op (.literal r₃₂ (reg.down (j:=8) (by decide)).data)
  have e₆ := Eval.binary .add (m:=t₅) r₃₂ r₃₂ r₀ (fit (8+n) (by omega))
    (by simp [Bin.apply,t₅,t₄,t₃,t₂,t₁,write,dim])
  have e₇ := Eval.binary .add (m:=t₆) r₃₂ r₃₂ r₀ (fit (8+n+n) (by omega))
    (by simp [Bin.apply,t₆,t₅,t₄,t₃,t₂,t₁,write,dim])
  have e₈ := Eval.binary .add (m:=t₇) r₃₂ r₃₂ r₁ (fit (8+n+n+β) (by omega))
    (by simp [Bin.apply,t₇,t₆,t₅,t₄,t₃,t₂,t₁,write,bound])
  have e₉ := Eval.binary .add (m:=t₈) r₃₂ r₃₂ r₄₉ (fit (n+(n+β+6)+2+k) (by omega))
    (by simp [Bin.apply,t₈,t₇,t₆,t₅,t₄,t₃,t₂,t₁,write,logQ]; omega)
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq (e₈.seq e₉))))))),
    ?_,?_,?_,write_same ..,?_⟩
  · simp [t₈,t₇,t₆,t₅,t₄,t₃,t₂,write]
  · simp [t₈,t₇,t₆,t₅,t₄,t₃,write]
  · simp [t₈,t₇,t₆,t₅,t₄,write]
  · intro j ha h₃₂ hb
    simp [t₈,t₇,t₆,t₅,t₄,t₃,t₂,t₁,write,h₃₂,show j ≠ 4 by omega,
      show j ≠ 40 by omega,show j ≠ 41 by omega,show j ≠ 42 by omega]

end MSSC.RAM.Flow.AxisK
