import MSSC.OrderCount
import MSSC.FlowStep
import MSSC.KronWidth

/-! A scan of sorted keys maintains two run lengths. Each arrival
adds the current count of opposite signs to the pair total. -/
namespace MSSC.RAM.Flow.OrderK

def Registers (m : Mem) (t : Tally) :=
  m 24 = t.lastKey ∧ m 25 = t.leftCount ∧ m 26 = t.rightCount ∧ m 27 = t.total

private def roll : Cmd :=
  .seq (.op (.sub 15 13 24))
  (.seq (.op (.add 24 13 2))
    (.branch 15 2 (.seq (.op (.literal 25 0)) (.op (.literal 26 0))) .skip))

def tally : Cmd :=
  .seq roll
    (.branch 14 2
      (.seq (.op (.add 25 25 3)) (.op (.add 27 27 26)))
      (.seq (.op (.add 26 26 3)) (.op (.add 27 27 25))))

variable {m : Mem} {w H W : Nat} {e : Entry} {t : Tally}

private theorem small_data {a : Nat} (h : a ≤ 2^w) (bits : w+4 ≤ W) : Data W (a : Int) :=
  Nat.le_trans (Kron.width_of_pow (m:=w) (by simpa using h)) (by omega)

private theorem roll_eval (h : Registers m t) (z : m 2 = 0) (key : m 13 = e.1)
    (order : t.lastKey ≤ e.1) (regs : Addr H W 27)
    (bound : e.1 ≤ 2^w) (bits : w+4 ≤ W) :
    ∃ u k, k ≤ 6 ∧ Eval H W roll m u k ∧ u 24 = e.1 ∧
      u 25 = ↑(if e.1 = t.lastKey then t.leftCount else 0 : Nat) ∧
      u 26 = ↑(if e.1 = t.lastKey then t.rightCount else 0 : Nat) ∧
      (∀ j, j < 15 ∨ 26 < j ∨ 16 ≤ j ∧ j ≤ 23 → u j = m j) := by
  obtain ⟨prev,l,r,_⟩ := h
  have reg (j : Nat) (hj : j ≤ 27) : Addr H W j := regs.down hj
  have r₂ := reg 2 (by decide)
  have r₁₃ := reg 13 (by decide)
  have r₁₅ := reg 15 (by decide)
  have r₂₄ := reg 24 (by decide)
  let a := write m 15 (e.1-t.lastKey : Nat)
  let b := write a 24 e.1
  have d := small_data (show e.1-t.lastKey ≤ 2^w by omega) bits
  have e₁ := Eval.binary .sub (m:=m) r₁₅ r₁₃ r₂₄ d
    (by rw [Bin.apply,key,prev,Int.natCast_sub order])
  have e₂ := Eval.binary .add (m:=a) r₂₄ r₁₃ r₂ (small_data bound bits)
    (by simp [Bin.apply,a,write,key,z])
  have diff : b 15 = ↑(e.1-t.lastKey : Nat) := by simp [b,a,write]
  by_cases eq : e.1 = t.lastKey
  · have off : b 15 ≤ 0 := by omega
    refine ⟨b,_,?_,e₁.seq (e₂.seq (.elseNonpos r₁₅ off (.skip _))),
      write_same ..,?_,?_,?_⟩
    · decide
    · simp [b,a,write,l,eq]
    · simp [b,a,write,r,eq]
    · intro j hj
      simp [b,a,write,show j ≠ 15 by omega,show j ≠ 24 by omega]
  · let c := write b 25 0
    let d' := write c 26 0
    have on : 0 < b 15 := by omega
    have data : Data W 0 := (reg 0 (by decide)).data
    have e₃ : Eval H W (.op (.literal 25 0)) b c 1 := .op (.literal (reg 25 (by decide)) data)
    have e₄ : Eval H W (.op (.literal 26 0)) c d' 1 := .op (.literal (reg 26 (by decide)) data)
    have ret : d' 2 ≤ 0 := by simp [d',c,b,a,write,z]
    refine ⟨d',_,?_,e₁.seq (e₂.seq (.thenPos r₁₅ on (e₃.seq e₄) r₂ ret)),?_,?_,?_,?_⟩
    · decide
    · simp [d',c,b,write]
    · simp [d',c,write,eq]
    · simp [d',eq]
    · intro j hj
      simp [d',c,b,a,write,show j ≠ 15 by omega,show j ≠ 24 by omega,
        show j ≠ 25 by omega,show j ≠ 26 by omega]

theorem tally_eval (h : Registers m t) (z : m 2 = 0) (o : m 3 = 1)
    (key : m 13 = e.1) (payload : m 14 = e.2) (order : t.lastKey ≤ e.1)
    (regs : Addr H W 27) (bound : e.1 ≤ 2^w) (l : (tallyStep t e).leftCount ≤ 2^w)
    (r : (tallyStep t e).rightCount ≤ 2^w) (tot : (tallyStep t e).total ≤ 2^w)
    (bits : w+4 ≤ W) :
    ∃ v k, k ≤ 15 ∧ Eval H W tally m v k ∧ Registers v (tallyStep t e) ∧
      (∀ j, j < 15 ∨ 27 < j ∨ 16 ≤ j ∧ j ≤ 23 → v j = m j) := by
  obtain ⟨u,k,cost,run,now,left,right,same⟩ :=
    roll_eval h z key order regs bound bits
  have reg (j : Nat) (hj : j ≤ 27) : Addr H W j := regs.down hj
  have r₃ := reg 3 (by decide)
  have r₁₄ := reg 14 (by decide)
  have r₂₅ := reg 25 (by decide)
  have r₂₆ := reg 26 (by decide)
  have total := (same 27 (by decide)).trans h.2.2.2
  have one := (same 3 (by decide)).trans o
  have val := (same 14 (by decide)).trans payload
  let L := if e.1 = t.lastKey then t.leftCount else 0
  let R := if e.1 = t.lastKey then t.rightCount else 0
  by_cases sign : 0 < e.2
  · have eq : tallyStep t e = ⟨e.1,L+1,R,t.total+R⟩ := by simp [tallyStep,sign,L,R]
    rw [eq] at l tot ⊢
    let a := write u 25 (L+1 : Nat)
    let b := write a 27 (t.total+R : Nat)
    have e₁ := Eval.binary .add (m:=u) r₂₅ r₂₅ r₃ (small_data l bits)
      (by simp [Bin.apply,left,one,L])
    have e₂ := Eval.binary .add (m:=a) regs regs r₂₆ (small_data tot bits)
      (by simp [Bin.apply,a,write,total,right,R])
    have ret : b 2 ≤ 0 := by simp [b,a,write,same 2 (by decide),z]
    refine ⟨b,_,?_,run.seq (.thenPos r₁₄ (by omega) (e₁.seq e₂) (reg 2 (by decide)) ret),?_,?_⟩
    · omega
    · simp [Registers,b,a,write,now,right,R]
    · intro j hj
      simp [b,a,write,show j ≠ 25 by omega,show j ≠ 27 by omega,same j (by omega)]
  · have eq : tallyStep t e = ⟨e.1,L,R+1,t.total+L⟩ := by simp [tallyStep,sign,L,R]
    rw [eq] at r tot ⊢
    let a := write u 26 (R+1 : Nat)
    let b := write a 27 (t.total+L : Nat)
    have e₁ := Eval.binary .add (m:=u) r₂₆ r₂₆ r₃ (small_data r bits)
      (by simp [Bin.apply,right,one,R])
    have e₂ := Eval.binary .add (m:=a) regs regs r₂₅ (small_data tot bits)
      (by simp [Bin.apply,a,write,total,left,L])
    refine ⟨b,_,?_,run.seq (.elseNonpos r₁₄ (by omega) (e₁.seq e₂)),?_,?_⟩
    · omega
    · simp [Registers,b,a,write,now,left,L]
    · intro j hj
      simp [b,a,write,show j ≠ 26 by omega,show j ≠ 27 by omega,same j (by omega)]

end MSSC.RAM.Flow.OrderK
