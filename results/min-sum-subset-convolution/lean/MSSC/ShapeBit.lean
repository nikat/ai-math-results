import MSSC.FlowStep
import MSSC.KronWidth

/-! Extract the same binary digit of three masks using an existing
power-of-two cursor. The zero and one registers are untouched. -/
namespace MSSC.RAM.Flow.ShapeK

variable {H W n i v a b c src dst : Nat} {m : Mem}

def bit (dst src : Nat) : Cmd :=
  .seq (.op (.div 12 src 11))
  (.seq (.op (.div 13 12 10))
  (.seq (.op (.mul 13 13 10))
        (.op (.sub dst 12 13))))

theorem bit_eval (two : m 10 = 2) (weight : m 11 = ↑(2^i : Nat)) (input : m src = v)
    (hd : 14 ≤ dst ∧ dst ≤ 16) (hs : 4 ≤ src ∧ src ≤ 7)
    (bound : v ≤ 2^n) (bits : 2*n+7 ≤ W) (regs : Addr H W 79) :
    ∃ t, Eval H W (bit dst src) m t 4 ∧ t dst = (if v.testBit i then 1 else 0) ∧
      (∀ j, j ≠ 12 → j ≠ 13 → j ≠ dst → t j = m j) := by
  have r₁₀ := regs.down (j:=10) (by decide)
  have r₁₂ := regs.down (j:=12) (by decide)
  have r₁₃ := regs.down (j:=13) (by decide)
  have fit (j : Nat) (le : j ≤ 2^n) : Data W (j : Int) :=
    Nat.le_trans (Kron.width_of_pow (m:=n) (by simpa using le)) (by omega)
  let q := v / 2^i
  have le : q ≤ 2^n := Nat.le_trans (Nat.div_le_self ..) bound
  let u := write m 12 q
  let s := write u 13 (q/2 : Nat)
  let r := write s 13 (q/2*2 : Nat)
  have e₁ := Eval.binary .div (m:=m) r₁₂ (regs.down (j:=src) (by omega))
    (regs.down (j:=11) (by decide)) (fit q le)
    (by rw [Bin.apply,input,weight,Int.natCast_ediv])
  have e₂ := Eval.binary .div (m:=u) r₁₃ r₁₂ r₁₀ (fit (q/2) (by omega))
    (by simp only [Bin.apply,u,write_same,write_other (by decide : 10 ≠ 12),two]
        rw [Int.natCast_ediv]; rfl)
  have e₃ := Eval.binary .mul (m:=s) r₁₃ r₁₃ r₁₀ (fit (q/2*2) (by omega))
    (by simp [Bin.apply,s,u,write,two])
  have e₄ := Eval.binary .sub (m:=r) (regs.down (j:=dst) (by omega)) r₁₂ r₁₃
    (fit (q%2) (Nat.le_trans (Nat.mod_le ..) le))
    (by simp [Bin.apply,r,s,u,write]; omega)
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq e₄)),?_,?_⟩
  · simp only [write_same,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
    unfold q
    split <;> omega
  · intro j h₁ h₂ h₃
    simp [r,s,u,write,h₁,h₂,h₃]

def three : Cmd := .seq (bit 14 4) (.seq (bit 15 5) (bit 16 6))

theorem three_eval (two : m 10 = 2) (weight : m 11 = ↑(2^i : Nat))
    (first : m 4 = a) (second : m 5 = b) (third : m 6 = c)
    (ha : a ≤ 2^n) (hb : b ≤ 2^n) (hc : c ≤ 2^n)
    (bits : 2*n+7 ≤ W) (regs : Addr H W 79) :
    ∃ t, Eval H W three m t 12 ∧ t 14 = (if a.testBit i then 1 else 0) ∧
      t 15 = (if b.testBit i then 1 else 0) ∧ t 16 = (if c.testBit i then 1 else 0) ∧
      (∀ j, j < 12 ∨ 16 < j → t j = m j) := by
  obtain ⟨u,e₁,v₁,f₁⟩ := bit_eval (dst:=14) two weight first (by decide) (by decide) ha bits regs
  have read (j : Nat) (hj : j < 12) : u j = m j := f₁ _ (by omega) (by omega) (by omega)
  obtain ⟨s,e₂,v₂,f₂⟩ := bit_eval (dst:=15) ((read 10 (by decide)).trans two)
    ((read 11 (by decide)).trans weight) ((read 5 (by decide)).trans second)
    (by decide) (by decide) hb bits regs
  have keep (j : Nat) (hj : j < 12) : s j = m j :=
    (f₂ _ (by omega) (by omega) (by omega)).trans (read _ hj)
  obtain ⟨t,e₃,v₃,f₃⟩ := bit_eval (dst:=16) ((keep 10 (by decide)).trans two)
    ((keep 11 (by decide)).trans weight) ((keep 6 (by decide)).trans third)
    (by decide) (by decide) hc bits regs
  refine ⟨_,e₁.seq (e₂.seq e₃),?_,?_,v₃,?_⟩
  · rw [f₃ 14 (by decide) (by decide) (by decide),f₂ 14 (by decide) (by decide) (by decide),v₁]
  · rw [f₃ 15 (by decide) (by decide) (by decide),v₂]
  · intro j hj
    rw [f₃ j (by omega) (by omega) (by omega),f₂ j (by omega) (by omega) (by omega),
      f₁ j (by omega) (by omega) (by omega)]

end MSSC.RAM.Flow.ShapeK
