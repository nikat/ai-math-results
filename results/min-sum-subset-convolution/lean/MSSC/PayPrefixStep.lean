import MSSC.CellSumKeys

/-! A payment record uses both coordinates for its structural key.
Only the second coordinate is needed to index the weight table. -/
namespace MSSC.RAM.Flow.CellSumK
open Covering Covering.Join

variable {n H W a b p r i K V : Nat} {m : Mem}

def readPayment : Cmd :=
  .seq (.op (.load 11 21))
  (.seq (.op (.add 21 21 3))
  (.seq (.op (.load 12 21))
  (.seq (.op (.add 21 21 3))
  (.seq (.op (.mul 11 11 28))
  (.seq (.op (.add 11 11 12))
  (.seq (.op (.add 12 27 12))
        (.op (.load 12 12))))))))

theorem readPayment_eval (l : Label n) (one : m 3 = 1) (src : m 21 = a) (base : m 27 = p)
    (radix : m 28 = ↑(2^n : Nat)) (fst : m a = l.1.val) (snd : m (a+1) = l.2.val)
    (entry : m (p+l.2.val) = V) (lo : 80 ≤ a) (far : Addr H W (a+2))
    (low : 80 ≤ p) (last : Addr H W (p+2^n)) (bits : 2*n+2 ≤ W) (fit : Data W (V : Int)) :
    ∃ t, Eval H W readPayment m t 8 ∧ t 21 = ↑(a+2 : Nat) ∧
      t 11 = cellIndex l ∧ t 12 = V ∧
      (∀ j, j ≠ 11 → j ≠ 12 → j ≠ 21 → t j = m j) := by
  have reg (i : Nat) (hi : i ≤ 28) : Addr H W i := far.down (by omega)
  have r₃ := reg 3 (by decide)
  have r₁₁ := reg 11 (by decide)
  have r₁₂ := reg 12 (by decide)
  have r₂₁ := reg 21 (by decide)
  have a₁ := far.down (j:=a+1) (by omega)
  have loc := last.down (j:=p+l.2.val) (by omega)
  have dk := ShiftK.fit bits (Nat.le_of_lt (cellIndex_lt l))
  have dt := ShiftK.fit (by omega : n+2 ≤ W) (Nat.le_of_lt l.1.isLt)
  have dj := ShiftK.fit (by omega : n+2 ≤ W) (Nat.le_of_lt l.2.isLt)
  let s₁ := write m 11 l.1.val
  let s₂ := write s₁ 21 (a+1 : Nat)
  let s₃ := write s₂ 12 l.2.val
  let s₄ := write s₃ 21 (a+2 : Nat)
  let s₅ := write s₄ 11 (l.1.val*2^n : Nat)
  let s₆ := write s₅ 11 (cellIndex l)
  let s₇ := write s₆ 12 (p+l.2.val : Nat)
  have e₁ := Eval.load r₁₁ r₂₁ (far.down (by omega)) dt src fst
  have e₂ := Eval.binary .add (m:=s₁) r₂₁ r₂₁ r₃ a₁.data
    (by simp [Bin.apply,s₁,write,src,one])
  have e₃ := Eval.load (m:=s₂) r₁₂ r₂₁ a₁ dj (write_same ..)
    (by simp [s₂,s₁,write,show a+1 ≠ 21 by omega,show a+1 ≠ 11 by omega,snd])
  have e₄ := Eval.binary .add (m:=s₃) r₂₁ r₂₁ r₃ far.data
    (by simp [Bin.apply,s₃,s₂,s₁,write,one] <;> omega)
  have e₅ := Eval.binary .mul (m:=s₄) r₁₁ r₁₁ (reg 28 (by decide))
    (ScoreK.data_le dk (Nat.le_add_right (l.1.val*2^n) l.2.val))
    (by simp [Bin.apply,s₄,s₃,s₂,s₁,write,radix])
  have e₆ := Eval.binary .add (m:=s₅) r₁₁ r₁₁ r₁₂ dk
    (by simp [Bin.apply,s₅,s₄,s₃,write,cellIndex])
  have e₇ := Eval.binary .add (m:=s₆) r₁₂ (reg 27 (by decide)) r₁₂ loc.data
    (by simp [Bin.apply,s₆,s₅,s₄,s₃,s₂,s₁,write,base])
  have e₈ := Eval.load (m:=s₇) r₁₂ r₁₂ loc fit (write_same ..)
    (by simp [s₇,s₆,s₅,s₄,s₃,s₂,s₁,write,show p+l.2.val ≠ 11 by omega,
      show p+l.2.val ≠ 12 by omega,show p+l.2.val ≠ 21 by omega,entry])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq e₈)))))),
    ?_,?_,write_same ..,?_⟩
  · simp [s₇,s₆,s₅,s₄,write]
  · simp [s₇,s₆,write]
  · intro j x y z
    simp [s₇,s₆,s₅,s₄,s₃,s₂,s₁,write,x,y,z]

private def pushPayment (i : Nat) : Cmd :=
  .seq (.op (.store 29 i)) (.op (.add 29 29 3))

private theorem pushPayment_eval {x : Int} (one : m 3 = 1) (src : m i = x) (dst : m 29 = b)
    (lo : 80 ≤ b) (last : Addr H W (b+1)) (reg : Addr H W i) (fit : Data W x) :
    ∃ t, Eval H W (pushPayment i) m t 2 ∧ t b = x ∧ t 29 = ↑(b+1 : Nat) ∧
      (∀ j, j ≠ 29 → j ≠ b → t j = m j) := by
  have cur := last.down (j:=29) (by omega)
  have e₁ := Eval.store cur reg (last.down (by omega)) fit dst src
  have e₂ := Eval.binary .add (m:=write m b x) cur cur (last.down (j:=3) (by omega))
    last.data (by simp [Bin.apply,write,show 29 ≠ b by omega,show 3 ≠ b by omega,dst,one])
  refine ⟨_,e₁.seq e₂,?_,write_same ..,?_⟩
  · simp [write,show b ≠ 29 by omega]
  · intro j h k
    simp [write,h,k]

def writePayment : Cmd :=
  .seq (pushPayment 11) (.seq (pushPayment 2) (.seq (pushPayment 12) (.op (.sub 25 25 3))))

theorem writePayment_eval (zero : m 2 = 0) (one : m 3 = 1) (rem : m 25 = ↑(r+1 : Nat))
    (key : m 11 = K) (val : m 12 = V) (dst : m 29 = b) (lo : 80 ≤ b) (last : Addr H W (b+3))
    (ctr : Addr H W r) (fit : Data W (K : Int)) (dv : Data W (V : Int)) :
    ∃ t, Eval H W writePayment m t 7 ∧ t 25 = r ∧ t 29 = ↑(b+3 : Nat) ∧
      t b = K ∧ t (b+1) = 0 ∧ t (b+2) = V ∧
      (∀ j, j ≠ 25 → j ≠ 29 → j < b ∨ b+3 ≤ j → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 29) : Addr H W j := last.down (by omega)
  have cnt := reg 25 (by decide)
  have dz : Data W 0 := (reg 0 (by decide)).data
  obtain ⟨u,e₁,h₁,d₁,s₁⟩ := pushPayment_eval one key dst lo
    (last.down (by omega)) (reg 11 (by decide)) fit
  have pass (j : Nat) (hj : j < 29) := s₁ j (by omega) (by omega)
  obtain ⟨v,e₂,h₂,d₂,s₂⟩ := pushPayment_eval ((pass _ (by decide)).trans one)
    ((pass _ (by decide)).trans zero) d₁ (by omega) (last.down (by omega)) (reg 2 (by decide)) dz
  have keep (j : Nat) (hj : j < 29) := (s₂ j (by omega) (by omega)).trans (pass _ hj)
  obtain ⟨w,e₃,h₃,d₃,s₃⟩ := pushPayment_eval ((keep _ (by decide)).trans one)
    ((keep _ (by decide)).trans val) d₂ (by omega) last (reg 12 (by decide)) dv
  have safe (j : Nat) (hj : j < 29) := (s₃ j (by omega) (by omega)).trans (keep _ hj)
  have dec := Eval.binary .sub (m:=w) cnt cnt (reg 3 (by decide)) ctr.data
    (by simp [Bin.apply,safe _ (by decide : 25 < 29),safe _ (by decide : 3 < 29),one,rem])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq dec)),write_same ..,(write_other (by decide) _ _).trans d₃,
    ?_,?_,?_,?_⟩
  · rw [write_other (by omega : b ≠ 25),s₃ _ (by omega) (by omega),s₂ _ (by omega) (by omega),h₁]
  · rw [write_other (by omega : b+1 ≠ 25),s₃ _ (by omega) (by omega),h₂]
  · rw [write_other (by omega : b+2 ≠ 25),h₃]
  · intro j h₁ h₂ away
    rw [write_other h₁,s₃ _ h₂ (by omega),s₂ _ h₂ (by omega),s₁ _ h₂ (by omega)]

end MSSC.RAM.Flow.CellSumK
