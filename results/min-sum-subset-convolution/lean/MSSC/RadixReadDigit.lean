import MSSC.RadixLayout

/-! Read successive digits of the quotient in register 35. Each step
advances the record cursor in register 28 before storing its digit. -/
namespace MSSC.RAM.Flow.Radix

variable {n H W p : Nat} {m : Mem} {x : Int}

private theorem smaller_data {y : Int} (fits : Data W x) (lo : 0 ≤ y) (hi : y ≤ x) :
    Data W y := by
  have cap : Addr (x.natAbs+1) W x.natAbs := ⟨Nat.le_refl _, fits⟩
  exact (cap.down (j := y.natAbs) (by omega)).width

theorem quotient_data {y : Int} (fits : Data W x) (lo : 0 ≤ x) (pos : 0 < y) :
    Data W (x / y) :=
  smaller_data fits (Int.ediv_nonneg lo (Int.le_of_lt pos)) (Int.ediv_le_self _ lo)

private def stepDigit : Cmd :=
  .seq (.op (.div 36 35 32))
  (.seq (.op (.mul 37 32 36))
  (.seq (.op (.sub 37 35 37))
  (.seq (.op (.add 35 36 2))
  (.seq (.op (.add 28 28 3))
        (.op (.store 28 37))))))

private theorem stepDigit_eval (z : m 2 = 0) (o : m 3 = 1)
    (ptr : m 28 = p) (base : m 32 = radix n) (num : m 35 = x)
    (value : 0 ≤ x) (fits : Data W x) (far : 64 ≤ p) (last : Addr H W (p+1)) :
    ∃ t, Eval H W stepDigit m t 6 ∧ t (p+1) = x % radix n ∧
      t 28 = ↑(p+1 : Nat) ∧ t 35 = x / radix n ∧
      (∀ j, j ≠ 28 → (j < 35 ∨ 37 < j) → j ≠ p+1 → t j = m j) := by
  have r₂ : Addr H W 2 := last.down (by omega)
  have r₃ : Addr H W 3 := last.down (by omega)
  have r₂₈ : Addr H W 28 := last.down (by omega)
  have r₃₂ : Addr H W 32 := last.down (by omega)
  have r₃₅ : Addr H W 35 := last.down (by omega)
  have r₃₆ : Addr H W 36 := last.down (by omega)
  have r₃₇ : Addr H W 37 := last.down (by omega)
  have rp := radix_pos n
  have eq := Int.mul_ediv_add_emod x (radix n)
  have dlo := Int.emod_nonneg x (Int.ne_of_gt rp)
  have plo := Int.mul_nonneg (Int.le_of_lt rp) (Int.ediv_nonneg value (Int.le_of_lt rp))
  have qfit := quotient_data fits value rp
  have pfit := smaller_data fits plo (by omega)
  have dfit := smaller_data fits dlo (by omega)
  let s₁ := write m 36 (x / radix n)
  let s₂ := write s₁ 37 (radix n * (x / radix n))
  let s₃ := write s₂ 37 (x % radix n)
  let s₄ := write s₃ 35 (x / radix n)
  let s₅ := write s₄ 28 (p+1 : Nat)
  have e₁ := Eval.binary .div (m:=m) r₃₆ r₃₅ r₃₂ qfit
    (by simp [Bin.apply,num,base])
  have e₂ := Eval.binary .mul (m:=s₁) r₃₇ r₃₂ r₃₆ pfit
    (by simp [Bin.apply,s₁,write,base])
  have e₃ := Eval.binary .sub (m:=s₂) r₃₇ r₃₅ r₃₇ dfit
    (by simp [Bin.apply,s₂,s₁,write,num,Int.emod_def])
  have e₄ := Eval.binary .add (m:=s₃) r₃₅ r₃₆ r₂ qfit
    (by simp [Bin.apply,s₃,s₂,s₁,write,z])
  have e₅ := Eval.binary .add (m:=s₄) r₂₈ r₂₈ r₃ last.data
    (by simp [Bin.apply,s₄,s₃,s₂,s₁,write,ptr,o])
  have e₆ := Eval.store (m:=s₅) r₂₈ r₃₇ last dfit (write_same ..)
    (by simp [s₅,s₄,s₃,write])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq e₆)))),write_same ..,?_,?_,?_⟩
  · rw [write_other (show 28 ≠ p+1 by omega)]
    exact write_same ..
  · simp [s₅,s₄,write,show 35 ≠ p+1 by omega]
  · intro j ne hj away
    simp [s₅,s₄,s₃,s₂,s₁,write,ne,away,show j ≠ 35 by omega,
      show j ≠ 36 by omega,show j ≠ 37 by omega]

def readDigits : Cmd := .seq stepDigit stepDigit

theorem readDigits_eval {e : Nat} (z : m 2 = 0) (o : m 3 = 1)
    (ptr : m 28 = p) (base : m 32 = radix n) (num : m 35 = x / radix n ^ e)
    (value : 0 ≤ x) (fits : Data W x) (far : 64 ≤ p) (last : Addr H W (p+2)) :
    ∃ t, Eval H W readDigits m t 12 ∧
      (∀ b : Nat, b ≤ 1 → t (p+1+b) = digit n (e+b) x) ∧
      (∀ j, j ≠ 28 → (j < 35 ∨ 37 < j) → j ≠ p+1 → j ≠ p+2 → t j = m j) := by
  have pos : 0 < radix n ^ e := Int.pow_pos (radix_pos n)
  have qlo := Int.ediv_nonneg value (Int.le_of_lt pos)
  have qfit := quotient_data fits value pos
  obtain ⟨u,first,d₀,ptr',num',frame⟩ :=
    stepDigit_eval z o ptr base num qlo qfit far (last.down (by omega))
  obtain ⟨t,second,d₁,_,_,keep⟩ := stepDigit_eval
    ((frame 2 (by decide) (by decide) (by omega)).trans z)
    ((frame 3 (by decide) (by decide) (by omega)).trans o) ptr'
    ((frame 32 (by decide) (by decide) (by omega)).trans base) num'
    (Int.ediv_nonneg qlo (Int.le_of_lt (radix_pos n)))
    (quotient_data qfit qlo (radix_pos n)) (by omega) last
  refine ⟨_,first.seq second,?_,fun j ne hj a b => (keep j ne hj b).trans (frame j ne hj a)⟩
  intro b hb
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · exact (keep _ (by omega) (by omega) (by omega)).trans d₀
  · rw [Int.ediv_ediv_of_nonneg (Int.le_of_lt pos),←Int.pow_succ] at d₁
    exact d₁

end MSSC.RAM.Flow.Radix
