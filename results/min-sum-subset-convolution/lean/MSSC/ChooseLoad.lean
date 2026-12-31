import MSSC.ChooseState

/-! Decode the header of one class, then separate its local rank
from the rank of the remaining classes by quotient and remainder. -/
namespace MSSC.RAM.Flow.QuotaK

variable {H W n a r h C q L : Nat} {m : Mem}

def load : Cmd :=
  .seq (.op (.load 11 17))
  (.seq (.op (.add 17 17 3))
  (.seq (.op (.load 12 17))
  (.seq (.op (.add 17 17 3))
  (.seq (.op (.load 13 17))
        (.op (.add 17 17 3))))))

theorem load_eval (ptr : m 17 = a) (one : m 3 = 1)
    (width : m a = r) (need : m (a+1) = h) (count : m (a+2) = C)
    (lo : 80 ≤ a) (last : Addr H W (a+3))
    (dr : Data W (r : Int)) (dh : Data W (h : Int)) (dc : Data W (C : Int)) :
    ∃ t, Eval H W load m t 6 ∧ t 11 = r ∧ t 12 = h ∧ t 13 = C ∧ t 17 = ↑(a+3 : Nat) ∧
      (∀ j, j ≠ 11 → j ≠ 12 → j ≠ 13 → j ≠ 17 → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 17) : Addr H W j := last.down (by omega)
  have r₁₇ := reg 17 (by decide)
  have r₃ := reg 3 (by decide)
  have ah := last.down (j:=a+1) (by omega)
  have ac := last.down (j:=a+2) (by omega)
  let s₁ := write m 11 r
  let s₂ := write s₁ 17 (a+1 : Nat)
  let s₃ := write s₂ 12 h
  let s₄ := write s₃ 17 (a+2 : Nat)
  let s₅ := write s₄ 13 C
  have e₁ := Eval.load (reg 11 (by decide)) r₁₇ (last.down (by omega)) dr ptr width
  have e₂ := Eval.binary .add (m:=s₁) r₁₇ r₁₇ r₃ ah.data
    (by simp [Bin.apply,s₁,write,ptr,one])
  have e₃ := Eval.load (m:=s₂) (reg 12 (by decide)) r₁₇ ah dh (write_same ..)
    (by simp [s₂,s₁,write,show a+1 ≠ 17 by omega,show a+1 ≠ 11 by omega,need])
  have e₄ := Eval.binary .add (m:=s₃) r₁₇ r₁₇ r₃ ac.data
    (by simp [Bin.apply,s₃,s₂,s₁,write,one] <;> omega)
  have e₅ := Eval.load (m:=s₄) (reg 13 (by decide)) r₁₇ ac dc (write_same ..)
    (by simp [s₄,s₃,s₂,s₁,write,show a+2 ≠ 17 by omega,show a+2 ≠ 12 by omega,
      show a+2 ≠ 11 by omega,count])
  have e₆ := Eval.binary .add (m:=s₅) r₁₇ r₁₇ r₃ last.data
    (by simp [Bin.apply,s₅,s₄,s₃,s₂,s₁,write,one] <;> omega)
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq e₆)))),?_,?_,?_,write_same ..,?_⟩
  · simp [s₅,s₄,s₃,s₂,s₁,write]
  · simp [s₅,s₄,s₃,write]
  · simp [s₅,write]
  · intro j h₁ h₂ h₃ h₄
    simp [s₅,s₄,s₃,s₂,s₁,write,h₁,h₂,h₃,h₄]

def rank : Cmd :=
  .seq (.op (.div 15 21 13))
  (.seq (.op (.mul 16 15 13))
  (.seq (.op (.sub 14 21 16))
  (.seq (.op (.add 21 15 2))
        (.op (.sub 20 20 3)))))

theorem rank_eval (count : m 13 = C) (index : m 21 = q) (rem : m 20 = ↑(L+1 : Nat))
    (zero : m 2 = 0) (one : m 3 = 1) (pos : 0 < C) (lt : q < 2^n) (bits : n+2 ≤ W)
    (regs : Addr H W 79) (left : Addr H W L) :
    ∃ t, Eval H W rank m t 5 ∧ t 14 = ↑(q%C : Nat) ∧ t 21 = ↑(q/C : Nat) ∧ t 20 = L ∧
      (∀ j, j ≠ 14 → j ≠ 15 → j ≠ 16 → j ≠ 20 → j ≠ 21 → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 79) : Addr H W j := regs.down hj
  have r₁₃ := reg 13 (by decide)
  have r₁₅ := reg 15 (by decide)
  have r₁₆ := reg 16 (by decide)
  have r₂₀ := reg 20 (by decide)
  have r₂₁ := reg 21 (by decide)
  have data (i : Nat) (le : i ≤ 2^n) : Data W (i : Int) :=
    Nat.le_trans (Kron.width_of_pow (m:=n) (by simpa using le)) bits
  have div : q/C ≤ 2^n :=
    Nat.div_le_of_le_mul (Nat.le_trans (Nat.le_of_lt lt) (Nat.le_mul_of_pos_left _ pos))
  have eq := Nat.div_add_mod q C
  rw [Nat.mul_comm] at eq
  let s₁ := write m 15 (q/C : Nat)
  let s₂ := write s₁ 16 (q/C*C : Nat)
  let s₃ := write s₂ 14 (q%C : Nat)
  let s₄ := write s₃ 21 (q/C : Nat)
  have e₁ := Eval.binary .div (m:=m) r₁₅ r₂₁ r₁₃ (data _ div)
    (by rw [Bin.apply,index,count,Int.natCast_ediv])
  have e₂ := Eval.binary .mul (m:=s₁) r₁₆ r₁₅ r₁₃ (data (q/C*C) (by omega))
    (by simp [Bin.apply,s₁,write,count])
  have e₃ := Eval.binary .sub (m:=s₂) (reg 14 (by decide)) r₂₁ r₁₆ (data (q%C) (by omega))
    (by
      have ident := congrArg (fun j : Nat => (j : Int)) eq
      simp at ident
      simp [Bin.apply,s₂,s₁,write,index]
      omega)
  have e₄ := Eval.binary .add (m:=s₃) r₂₁ r₁₅ (reg 2 (by decide)) (data _ div)
    (by simp [Bin.apply,s₃,s₂,s₁,write,zero])
  have e₅ := Eval.binary .sub (m:=s₄) r₂₀ r₂₀ (reg 3 (by decide)) left.data
    (by simp [Bin.apply,s₄,s₃,s₂,s₁,write,rem,one])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅))),?_,?_,write_same ..,?_⟩
  · simp [s₄,s₃,write]
  · simp [s₄,write]
  · intro j h₁ h₂ h₃ h₄ h₅
    simp [s₄,s₃,s₂,s₁,write,h₁,h₂,h₃,h₄,h₅]

end MSSC.RAM.Flow.QuotaK
