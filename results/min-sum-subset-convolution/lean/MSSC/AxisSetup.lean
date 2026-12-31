import MSSC.FlowPowers

/-! Initialize the table size and the spacing for signed coordinates.
Both exponents are inputs. A final multiplication by 32 supplies the
five extra bits of spacing. -/
namespace MSSC.RAM.Flow.AxisK

def setup : Cmd :=
  .seq (.op (.literal 2 0))
  (.seq (.op (.literal 3 1))
  (.seq (Scale.compute 0 15)
  (.seq (Scale.compute 1 10)
  (.seq (.op (.literal 4 32)) (.op (.mul 10 10 4))))))

def setupCost (n β : Nat) := 4*(n+β)+12

theorem setup_eval {n β H W : Nat} {m : Mem} (size : m 0 = n) (width : m 1 = β)
    (regs : Addr H W 79) (bits : n+β+12 ≤ W) :
    ∃ t, Eval H W setup m t (setupCost n β) ∧ t 2 = 0 ∧ t 3 = 1 ∧
      t 15 = ↑(2^n : Nat) ∧ t 10 = ↑(2^(β+5) : Nat) ∧
      (∀ j, j < 2 ∨ j = 8 ∨ j = 9 ∨ 16 ≤ j → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 79) : Addr H W j := regs.down hj
  let a := write m 2 0
  let b := write a 3 1
  have e₁ : Eval H W (.op (.literal 2 0)) m a 1 :=
    .op (.literal (reg 2 (by decide)) (reg 0 (by decide)).data)
  have e₂ : Eval H W (.op (.literal 3 1)) a b 1 :=
    .op (.literal (reg 3 (by decide)) (reg 1 (by decide)).data)
  obtain ⟨u,first,full,keep⟩ := Scale.compute_eval (m:=b) (by simp [b,a,write])
    (by simp [b]) (by simp [b,a,write,size]) (reg 12 (by decide)) (by omega)
    (Nat.le_refl n) (reg 0 (by decide)) (reg 15 (by decide))
  have z : u 2 = 0 := by
    rw [keep 2 (by decide) (by decide) (by decide)]
    simp [b,a,write]
  have o : u 3 = 1 := by
    rw [keep 3 (by decide) (by decide) (by decide)]
    simp [b]
  have len : u 1 = β := by
    rw [keep 1 (by decide) (by decide) (by decide)]
    simp [b,a,write,width]
  obtain ⟨v,second,scale,save⟩ := Scale.compute_eval z o len (reg 12 (by decide))
    (by omega) (Nat.le_refl β) (reg 1 (by decide)) (reg 10 (by decide))
  let s := write v 4 32
  have e₃ : Eval H W (.op (.literal 4 32)) v s 1 :=
    .op (.literal (reg 4 (by decide)) (reg 32 (by decide)).data)
  have fit : Data W ↑(2^(β+5) : Nat) := by
    have le : (↑(2^(β+5) : Nat) : Int).natAbs ≤ 2^(β+5) := by simp
    exact Nat.le_trans (Kron.width_of_pow le) (by omega)
  have e₄ := Eval.binary .mul (m:=s) (reg 10 (by decide)) (reg 10 (by decide))
    (reg 4 (by decide)) fit
    (by simp [Bin.apply,s,write,scale,Nat.pow_add])
  rw [setupCost,show 4*(n+β)+12 = 1+(1+(4*n+4+(4*β+4+(1+1)))) by omega]
  refine ⟨_,e₁.seq (e₂.seq (first.seq (second.seq (e₃.seq e₄)))),?_,?_,?_,write_same ..,?_⟩
  · simp [s,write,save 2 (by decide) (by decide) (by decide),z]
  · simp [s,write,save 3 (by decide) (by decide) (by decide),o]
  · simp [s,write,save 15 (by decide) (by decide) (by decide),full]
  · intro j hj
    rw [write_other (by omega)]
    unfold s
    rw [write_other (by omega),save j (by omega) (by omega) (by omega),
      keep j (by omega) (by omega) (by omega)]
    simp [b,a,write,show j ≠ 3 by omega,show j ≠ 2 by omega]

end MSSC.RAM.Flow.AxisK
