import MSSC.CellSumTotal

/-! Locate the report tape from its end pointer and the size of the raw
input. After summation, subtract the reported mass and divide exactly. -/
namespace MSSC.RAM.Flow.CellSumK

variable {H W a N C D K G : Nat} {m : Mem}

def setupTotal : Cmd :=
  .seq (.op (.literal 11 12))
  (.seq (.op (.mul 24 11 30))
  (.seq (.op (.add 24 28 24))
  (.seq (.op (.sub 25 34 24))
  (.seq (.op (.literal 11 2))
  (.seq (.op (.div 25 25 11))
  (.seq (.op (.literal 2 0))
  (.seq (.op (.literal 3 1))
        (.op (.literal 27 0)))))))))

theorem setupTotal_eval (src : m 28 = a) (len : m 30 = N)
    (ptr : m 34 = ↑(a+12*N+2*C : Nat)) (lo : 80 ≤ a) (far : Addr H W (a+12*N+2*C)) :
    ∃ t, Eval H W setupTotal m t 9 ∧ t 2 = 0 ∧ t 3 = 1 ∧
      t 24 = ↑(a+12*N : Nat) ∧ t 25 = C ∧ t 27 = 0 ∧
      (∀ j, (j < 11 ∨ 15 < j) → j ≠ 2 → j ≠ 3 → j ≠ 24 → j ≠ 25 → j ≠ 27 → t j = m j) := by
  have reg (i : Nat) (hi : i ≤ 34) : Addr H W i := far.down (by omega)
  have fit (i : Nat) (hi : i ≤ a+12*N+2*C) : Data W (i : Int) := (far.down hi).data
  have r₁₁ := reg 11 (by decide)
  have r₂₄ := reg 24 (by decide)
  have r₂₅ := reg 25 (by decide)
  let s₁ := write m 11 12
  let s₂ := write s₁ 24 (12*N : Nat)
  let s₃ := write s₂ 24 (a+12*N : Nat)
  let s₄ := write s₃ 25 (2*C : Nat)
  let s₅ := write s₄ 11 2
  let s₆ := write s₅ 25 C
  let s₇ := write s₆ 2 0
  let s₈ := write s₇ 3 1
  have e₁ : Eval H W (.op (.literal 11 12)) m s₁ 1 :=
    .op (.literal r₁₁ (reg 12 (by decide)).data)
  have e₂ := Eval.binary .mul (m:=s₁) r₂₄ r₁₁ (reg 30 (by decide)) (fit (12*N) (by omega))
    (by simp [Bin.apply,s₁,write,len])
  have e₃ := Eval.binary .add (m:=s₂) r₂₄ (reg 28 (by decide)) r₂₄ (fit (a+12*N) (by omega))
    (by simp [Bin.apply,s₂,s₁,write,src])
  have e₄ := Eval.binary .sub (m:=s₃) r₂₅ (reg 34 (by decide)) r₂₄ (fit (2*C) (by omega))
    (by simp [Bin.apply,s₃,s₂,s₁,write,ptr]; omega)
  have e₅ : Eval H W (.op (.literal 11 2)) s₄ s₅ 1 :=
    .op (.literal r₁₁ (reg 2 (by decide)).data)
  have e₆ := Eval.binary .div (m:=s₅) r₂₅ r₂₅ r₁₁ (fit C (by omega)) (by
    simp only [Bin.apply,s₅,s₄,write_same,write_other (by decide : 25 ≠ 11)]
    change ↑(2*C : Nat) / (↑(2 : Nat) : Int) = ↑C
    rw [←Int.natCast_ediv,Nat.mul_div_cancel_left C (by decide)])
  have e₇ : Eval H W (.op (.literal 2 0)) s₆ s₇ 1 :=
    .op (.literal (reg 2 (by decide)) (reg 0 (by decide)).data)
  have e₈ : Eval H W (.op (.literal 3 1)) s₇ s₈ 1 :=
    .op (.literal (reg 3 (by decide)) (reg 1 (by decide)).data)
  have e₉ : Eval H W (.op (.literal 27 0)) s₈ (write s₈ 27 0) 1 :=
    .op (.literal (reg 27 (by decide)) (reg 0 (by decide)).data)
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq (e₈.seq e₉))))))),
    ?_,?_,?_,?_,write_same ..,?_⟩
  · simp [s₈,s₇,write]
  · simp [s₈,write]
  · simp [s₈,s₇,s₆,s₅,s₄,s₃,write]
  · simp [s₈,s₇,s₆,write]
  · intro j hj p q r s t
    simp [s₈,s₇,s₆,s₅,s₄,s₃,s₂,s₁,write,p,q,r,s,t,show j ≠ 11 by omega]

def finishSum : Cmd := .seq (.op (.sub 27 35 27)) (.op (.div 27 27 36))

theorem finishSum_eval (acc : m 27 = C) (dense : m 35 = D) (kernel : m 36 = K)
    (pos : 0 < K) (eq : D = K*G+C) (regs : Addr H W 79) (fit : Data W (D : Int)) :
    ∃ t, Eval H W finishSum m t 2 ∧ t 27 = G ∧ (∀ j, j ≠ 27 → t j = m j) := by
  have diff := ScoreK.data_le fit (by omega : K*G ≤ D)
  have out := ScoreK.data_le diff (Nat.le_mul_of_pos_left G pos)
  have r₂₇ := regs.down (j:=27) (by decide)
  let s := write m 27 (K*G : Nat)
  have e₁ := Eval.binary .sub (m:=m) r₂₇ (regs.down (j:=35) (by decide)) r₂₇ diff
    (by simp [Bin.apply,dense,acc,eq])
  have e₂ := Eval.binary .div (m:=s) r₂₇ r₂₇ (regs.down (j:=36) (by decide)) out (by
    simp only [Bin.apply,s,write_same,write_other (by decide : 36 ≠ 27),kernel]
    rw [←Int.natCast_ediv,Nat.mul_div_cancel_left G pos])
  exact ⟨_,e₁.seq e₂,write_same ..,fun j hj => by simp [s,write,hj]⟩

end MSSC.RAM.Flow.CellSumK
