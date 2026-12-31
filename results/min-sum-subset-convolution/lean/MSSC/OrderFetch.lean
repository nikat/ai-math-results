import MSSC.FlowStep
import MSSC.KronWidth

/-! Read a sorted two-cell record and advance to the next one.
The four accumulators are initialized independently of the input. -/
namespace MSSC.RAM.Flow.OrderK

variable {K a r w H W : Nat} {val : Int} {m : Mem}

def fetch : Cmd :=
  .seq (.op (.load 13 20))
  (.seq (.op (.add 20 20 3))
  (.seq (.op (.load 14 20))
  (.seq (.op (.add 20 20 3)) (.op (.sub 22 22 3)))))

theorem fetch_eval (ptr : m 20 = a) (count : m 22 = ↑(r+1 : Nat)) (one : m 3 = 1)
    (src : m a = K) (payload : m (a+1) = val) (lo : 80 ≤ a)
    (last : Addr H W (a+2*(r+1))) (bound : K ≤ 2^w) (weight : val.natAbs ≤ 2^w)
    (bits : w+4 ≤ W) :
    ∃ t, Eval H W fetch m t 5 ∧ t 13 = K ∧ t 14 = val ∧ t 20 = ↑(a+2 : Nat) ∧ t 22 = r ∧
      (∀ j, j ≠ 13 → j ≠ 14 → j ≠ 20 → j ≠ 22 → t j = m j) := by
  have inc := last.down (j:=3) (by omega)
  have p := last.down (j:=20) (by omega)
  have n := last.down (j:=22) (by omega)
  have next := last.down (j:=a+1) (by omega)
  have key : Data W (K : Int) :=
    Nat.le_trans (Kron.width_of_pow (m:=w) (by simpa using bound)) (by omega)
  have fit : Data W val := Nat.le_trans (Kron.width_of_pow weight) (by omega)
  let t₁ := write m 13 K
  let t₂ := write t₁ 20 (a+1 : Nat)
  let t₃ := write t₂ 14 val
  let t₄ := write t₃ 20 (a+2 : Nat)
  have e₁ := Eval.load (last.down (j:=13) (by omega)) p (last.down (by omega)) key ptr src
  have e₂ := Eval.binary .add (m:=t₁) p p inc next.data (by simp [Bin.apply,t₁,write,ptr,one])
  have e₃ := Eval.load (m:=t₂) (last.down (j:=14) (by omega)) p next fit (write_same ..)
    (by simp [t₂,t₁,write,show a+1 ≠ 20 by omega,show a+1 ≠ 13 by omega,payload])
  have e₄ := Eval.binary .add (m:=t₃) p p inc (last.down (j:=a+2) (by omega)).data
    (by simp [Bin.apply,t₃,t₂,t₁,write,one] <;> omega)
  have e₅ := Eval.binary .sub (m:=t₄) n n inc (last.down (j:=r) (by omega)).data
    (by simp [Bin.apply,t₄,t₃,t₂,t₁,write,count,one])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅))),?_,?_,?_,write_same ..,?_⟩
  · simp [t₄,t₃,t₂,t₁,write]
  · simp [t₄,t₃,write]
  · simp [t₄,write]
  · intro j h₁ h₂ h₃ h₄
    simp [t₄,t₃,t₂,t₁,write,h₁,h₂,h₃,h₄]

def start : Cmd :=
  .seq (.op (.literal 24 0))
  (.seq (.op (.literal 25 0))
  (.seq (.op (.literal 26 0)) (.op (.literal 27 0))))

theorem start_eval (regs : Addr H W 27) :
    ∃ t, Eval H W start m t 4 ∧ t 24 = 0 ∧ t 25 = 0 ∧ t 26 = 0 ∧ t 27 = 0 ∧
      (∀ j, j < 24 ∨ 27 < j → t j = m j) := by
  have zero : Data W 0 := (regs.down (j:=0) (by decide)).data
  let x := write m 24 0
  let y := write x 25 0
  let z := write y 26 0
  have e₁ : Eval H W (.op (.literal 24 0)) m x 1 :=
    .op (.literal (regs.down (by decide)) zero)
  have e₂ : Eval H W (.op (.literal 25 0)) x y 1 :=
    .op (.literal (regs.down (by decide)) zero)
  have e₃ : Eval H W (.op (.literal 26 0)) y z 1 :=
    .op (.literal (regs.down (by decide)) zero)
  have e₄ : Eval H W (.op (.literal 27 0)) z (write z 27 0) 1 :=
    .op (.literal regs zero)
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq e₄)),?_,?_,?_,write_same ..,?_⟩
  · simp [z,y,x,write]
  · simp [z,y,write]
  · simp [z,write]
  · intro j hj
    simp [z,y,x,write,show j ≠ 24 by omega,show j ≠ 25 by omega,
      show j ≠ 26 by omega,show j ≠ 27 by omega]

end MSSC.RAM.Flow.OrderK
