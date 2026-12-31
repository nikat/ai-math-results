import MSSC.FlowStep

/-! Consume a dense count, a moving count and a positive kernel.
The identity D = K*G+C makes the division exact. -/
namespace MSSC.RAM.Flow.CellSumK

variable {H W a N A D C K G : Nat} {m : Mem}

private theorem smaller {x y : Nat} (fit : Data W (y : Int)) (le : x ≤ y) :
    Data W (x : Int) :=
  (Addr.down (H:=y+1) (i:=y) ⟨Nat.le_refl _,fit⟩ le).data

def step : Cmd :=
  .seq (.op (.load 11 24))
  (.seq (.op (.add 24 24 3))
  (.seq (.op (.load 12 24))
  (.seq (.op (.add 24 24 3))
  (.seq (.op (.load 13 24))
  (.seq (.op (.add 24 24 3))
  (.seq (.op (.sub 11 11 12))
  (.seq (.op (.div 11 11 13))
  (.seq (.op (.add 27 27 11))
        (.op (.sub 25 25 3))))))))))

theorem step_eval (_zero : m 2 = 0) (one : m 3 = 1)
    (src : m 24 = a) (rem : m 25 = ↑(N+1 : Nat)) (acc : m 27 = A)
    (dense : m a = D) (moving : m (a+1) = C) (kernel : m (a+2) = K)
    (eq : D = K*G+C) (pos : 0 < K) (far : Addr H W (a+3)) (lo : 80 ≤ a)
    (ctr : Addr H W (N+1)) (total : Data W ↑(A+G : Nat)) (fd : Data W (D : Int))
    (fk : Data W (K : Int)) :
    ∃ t, Eval H W step m t 10 ∧ t 24 = ↑(a+3 : Nat) ∧ t 25 = N ∧ t 27 = ↑(A+G : Nat) ∧
      (∀ j, (j < 11 ∨ 15 < j) → j ≠ 24 → j ≠ 25 → j ≠ 27 → t j = m j) := by
  have reg (i : Nat) (hi : i ≤ 27) : Addr H W i := far.down (by omega)
  have r₃ := reg 3 (by decide)
  have r₁₁ := reg 11 (by decide)
  have r₁₂ := reg 12 (by decide)
  have r₁₃ := reg 13 (by decide)
  have r₂₄ := reg 24 (by decide)
  have r₂₅ := reg 25 (by decide)
  have r₂₇ := reg 27 (by decide)
  have a₁ := far.down (j:=a+1) (by omega)
  have a₂ := far.down (j:=a+2) (by omega)
  have fc := smaller fd (by omega : C ≤ D)
  have diff := smaller fd (by omega : K*G ≤ D)
  have fg := smaller total (Nat.le_add_left G A)
  let s₁ := write m 11 D
  let s₂ := write s₁ 24 (a+1 : Nat)
  let s₃ := write s₂ 12 C
  let s₄ := write s₃ 24 (a+2 : Nat)
  let s₅ := write s₄ 13 K
  let s₆ := write s₅ 24 (a+3 : Nat)
  let s₇ := write s₆ 11 (K*G : Nat)
  let s₈ := write s₇ 11 G
  let s₉ := write s₈ 27 (A+G : Nat)
  have e₁ := Eval.load r₁₁ r₂₄ (far.down (by omega)) fd src dense
  have e₂ := Eval.binary .add (m:=s₁) r₂₄ r₂₄ r₃ a₁.data
    (by simp [Bin.apply,s₁,write,src,one])
  have e₃ := Eval.load (m:=s₂) r₁₂ r₂₄ a₁ fc (write_same ..)
    (by simp [s₂,s₁,write,show a+1 ≠ 24 by omega,show a+1 ≠ 11 by omega,moving])
  have e₄ := Eval.binary .add (m:=s₃) r₂₄ r₂₄ r₃ a₂.data
    (by simp [Bin.apply,s₃,s₂,s₁,write,one] <;> omega)
  have e₅ := Eval.load (m:=s₄) r₁₃ r₂₄ a₂ fk (write_same ..)
    (by simp [s₄,s₃,s₂,s₁,write,show a+2 ≠ 24 by omega,show a+2 ≠ 11 by omega,
      show a+2 ≠ 12 by omega,kernel])
  have e₆ := Eval.binary .add (m:=s₅) r₂₄ r₂₄ r₃ far.data
    (by simp [Bin.apply,s₅,s₄,s₃,s₂,s₁,write,one] <;> omega)
  have e₇ := Eval.binary .sub (m:=s₆) r₁₁ r₁₁ r₁₂ diff
    (by simp [Bin.apply,s₆,s₅,s₄,s₃,s₂,s₁,write,eq])
  have e₈ := Eval.binary .div (m:=s₇) r₁₁ r₁₁ r₁₃ fg (by
    simp only [Bin.apply,s₇,s₆,s₅,write_same,write_other (by decide : 13 ≠ 11),
      write_other (by decide : 13 ≠ 24)]
    rw [←Int.natCast_ediv,Nat.mul_div_cancel_left G pos])
  have e₉ := Eval.binary .add (m:=s₈) r₂₇ r₂₇ r₁₁ total
    (by simp [Bin.apply,s₈,s₇,s₆,s₅,s₄,s₃,s₂,s₁,write,acc])
  have e₁₀ := Eval.binary .sub (m:=s₉) r₂₅ r₂₅ r₃ (ctr.down (j:=N) (by omega)).data
    (by simp [Bin.apply,s₉,s₈,s₇,s₆,s₅,s₄,s₃,s₂,s₁,write,rem,one])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq (e₈.seq (e₉.seq e₁₀)))))))),
    ?_,write_same ..,?_,?_⟩
  · simp [s₉,s₈,s₇,s₆,write]
  · simp [s₉,write]
  · intro j hj a b c
    simp [s₉,s₈,s₇,s₆,s₅,s₄,s₃,s₂,s₁,write,a,b,c,show j ≠ 11 by omega,
      show j ≠ 12 by omega,show j ≠ 13 by omega]

end MSSC.RAM.Flow.CellSumK
