import MSSC.FlowStep

/-! Start the table of shifts with zero. Each new basis element
doubles its length by extending the old table in place. -/
namespace MSSC.RAM.Flow.ShiftK

variable {H W a b L K w : Nat} {m : Mem}

def seed : Cmd :=
  .seq (.op (.literal 2 0))
  (.seq (.op (.literal 3 1))
  (.seq (.op (.literal 10 2))
  (.seq (.op (.literal 26 1)) (.op (.store 28 2)))))

theorem seed_eval (_src : m 24 = a) (_len : m 25 = L) (dst : m 28 = b)
    (lo : 80 ≤ a) (sep : a+L ≤ b) (last : Addr H W (b+1)) :
    ∃ t, Eval H W seed m t 5 ∧ t 2 = 0 ∧ t 3 = 1 ∧ t 10 = 2 ∧ t 26 = 1 ∧ t b = 0 ∧
      (∀ j, j ≠ 2 → j ≠ 3 → j ≠ 10 → j ≠ 26 → j ≠ b → t j = m j) := by
  have reg (i : Nat) (hi : i ≤ 28) : Addr H W i := last.down (by omega)
  have zero := (reg 0 (by decide)).data
  have one := (reg 1 (by decide)).data
  have r₂ := reg 2 (by decide)
  let t₁ := write m 2 0
  let t₂ := write t₁ 3 1
  let t₃ := write t₂ 10 2
  let t₄ := write t₃ 26 1
  have e₁ : Eval H W (.op (.literal 2 0)) m t₁ 1 := .op (.literal r₂ zero)
  have e₂ : Eval H W (.op (.literal 3 1)) t₁ t₂ 1 := .op (.literal (reg 3 (by decide)) one)
  have e₃ : Eval H W (.op (.literal 10 2)) t₂ t₃ 1 := .op (.literal (reg 10 (by decide)) r₂.data)
  have e₄ : Eval H W (.op (.literal 26 1)) t₃ t₄ 1 := .op (.literal (reg 26 (by decide)) one)
  have e₅ := Eval.store (m:=t₄) (reg 28 (by decide)) r₂ (last.down (j:=b) (by omega)) zero
    (by simp [t₄,t₃,t₂,t₁,write,dst]) (by simp [t₄,t₃,t₂,t₁,write])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅))),?_,?_,?_,?_,write_same ..,?_⟩
  · simp [t₄,t₃,t₂,t₁,write,show 2 ≠ b by omega]
  · simp [t₄,t₃,t₂,write,show 3 ≠ b by omega]
  · simp [t₄,t₃,write,show 10 ≠ b by omega]
  · simp [t₄,write,show 26 ≠ b by omega]
  · intro j h₂ h₃ h₁₀ h₂₆ hb
    simp [t₄,t₃,t₂,t₁,write,h₂,h₃,h₁₀,h₂₆,hb]

def prepare : Cmd :=
  .seq (.op (.load 5 24))
  (.seq (.op (.add 21 28 2))
  (.seq (.op (.add 22 28 26))
  (.seq (.op (.add 23 26 2))
  (.seq (.op (.add 24 24 3))
  (.seq (.op (.sub 25 25 3)) (.op (.add 26 26 26)))))))

theorem prepare_eval (one : m 3 = 1) (z : m 2 = 0) (src : m 24 = a)
    (rem : m 25 = ↑(L+1 : Nat)) (dst : m 28 = b) (count : m 26 = K) (read : m a = w)
    (lo : 80 ≤ a) (sep : a+L+1 ≤ b) (last : Addr H W (b+K+K)) (fit : Data W (w : Int)) :
    ∃ t, Eval H W prepare m t 7 ∧ t 5 = w ∧ t 21 = b ∧ t 22 = ↑(b+K : Nat) ∧
      t 23 = K ∧ t 24 = ↑(a+1 : Nat) ∧ t 25 = L ∧ t 26 = ↑(K+K : Nat) ∧
      (∀ j, j ≠ 5 → (j < 21 ∨ 26 < j) → t j = m j) := by
  have reg (i : Nat) (hi : i ≤ 28) : Addr H W i := last.down (by omega)
  have r₂ := reg 2 (by decide)
  have r₃ := reg 3 (by decide)
  have r₂₄ := reg 24 (by decide)
  have r₂₅ := reg 25 (by decide)
  have r₂₆ := reg 26 (by decide)
  have r₂₈ := reg 28 (by decide)
  let t₁ := write m 5 w
  let t₂ := write t₁ 21 b
  let t₃ := write t₂ 22 (b+K : Nat)
  let t₄ := write t₃ 23 K
  let t₅ := write t₄ 24 (a+1 : Nat)
  let t₆ := write t₅ 25 L
  have e₁ := Eval.load (reg 5 (by decide)) r₂₄ (last.down (by omega)) fit src read
  have e₂ := Eval.binary .add (m:=t₁) (reg 21 (by decide)) r₂₈ r₂
    (last.down (j:=b) (by omega)).data (by simp [Bin.apply,t₁,write,dst,z])
  have e₃ := Eval.binary .add (m:=t₂) (reg 22 (by decide)) r₂₈ r₂₆
    (last.down (j:=b+K) (by omega)).data (by simp [Bin.apply,t₂,t₁,write,dst,count])
  have e₄ := Eval.binary .add (m:=t₃) (reg 23 (by decide)) r₂₆ r₂
    (last.down (j:=K) (by omega)).data (by simp [Bin.apply,t₃,t₂,t₁,write,count,z])
  have e₅ := Eval.binary .add (m:=t₄) r₂₄ r₂₄ r₃
    (last.down (j:=a+1) (by omega)).data (by simp [Bin.apply,t₄,t₃,t₂,t₁,write,src,one])
  have e₆ := Eval.binary .sub (m:=t₅) r₂₅ r₂₅ r₃
    (last.down (j:=L) (by omega)).data (by simp [Bin.apply,t₅,t₄,t₃,t₂,t₁,write,rem,one])
  have e₇ := Eval.binary .add (m:=t₆) r₂₆ r₂₆ r₂₆
    (last.down (j:=K+K) (by omega)).data (by simp [Bin.apply,t₆,t₅,t₄,t₃,t₂,t₁,write,count])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq e₇))))),
    ?_,?_,?_,?_,?_,?_,write_same ..,?_⟩
  · simp [t₆,t₅,t₄,t₃,t₂,t₁,write]
  · simp [t₆,t₅,t₄,t₃,t₂,write]
  · simp [t₆,t₅,t₄,t₃,write]
  · simp [t₆,t₅,t₄,write]
  · simp [t₆,t₅,write]
  · simp [t₆,write]
  · intro j h₅ hj
    simp [t₆,t₅,t₄,t₃,t₂,t₁,write,h₅,show j ≠ 21 by omega,show j ≠ 22 by omega,
      show j ≠ 23 by omega,show j ≠ 24 by omega,show j ≠ 25 by omega,show j ≠ 26 by omega]

end MSSC.RAM.Flow.ShiftK
