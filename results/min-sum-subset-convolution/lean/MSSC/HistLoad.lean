import MSSC.FlowStep

/-! Read one triple from a sparse input stream and add its signed
weight to a histogram cell selected by the caller. -/
namespace MSSC.RAM.Flow.HistK

variable {H W a b i r : Nat} {m : Mem} {value delta : Int}

def fetch : Cmd :=
  .seq (.op (.load 10 22))
  (.seq (.op (.add 22 22 3))
  (.seq (.op (.load 11 22))
  (.seq (.op (.add 22 22 3))
  (.seq (.op (.load 12 22))
        (.op (.add 22 22 3))))))

theorem fetch_eval (ptr : m 22 = a) (one : m 3 = 1) (src : m a = i)
    (keyIn : m (a+1) = value) (weight : m (a+2) = delta)
    (lo : 80 ≤ a) (last : Addr H W (a+3))
    (idx : Data W (i : Int)) (val : Data W value) (inc : Data W delta) :
    ∃ t, Eval H W fetch m t 6 ∧ t 10 = i ∧ t 11 = value ∧ t 12 = delta ∧
      t 22 = ↑(a+3 : Nat) ∧ (∀ j, j < 10 ∨ 19 < j → j ≠ 22 → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 22) : Addr H W j := last.down (by omega)
  have r₂₂ := reg 22 (by decide)
  have r₃ := reg 3 (by decide)
  have next : Addr H W (a+1) := last.down (by omega)
  have endIn : Addr H W (a+2) := last.down (by omega)
  let x := write m 10 i
  let y := write x 22 (a+1 : Nat)
  let z := write y 11 value
  let u := write z 22 (a+2 : Nat)
  let v := write u 12 delta
  have e₁ := Eval.load (reg 10 (by decide)) r₂₂ (last.down (by omega)) idx ptr src
  have e₂ := Eval.binary .add (m:=x) r₂₂ r₂₂ r₃ next.data (by simp [Bin.apply,x,write,ptr,one])
  have e₃ := Eval.load (m:=y) (reg 11 (by decide)) r₂₂ next val (write_same ..)
    (by simp [y,x,write,show a+1 ≠ 22 by omega,show a+1 ≠ 10 by omega,keyIn])
  have e₄ := Eval.binary .add (m:=z) r₂₂ r₂₂ r₃ endIn.data
    (by simp [Bin.apply,z,y,x,write,one] <;> omega)
  have e₅ := Eval.load (m:=u) (reg 12 (by decide)) r₂₂ endIn inc (write_same ..)
    (by simp [u,z,y,x,write,show a+2 ≠ 22 by omega,show a+2 ≠ 11 by omega,
      show a+2 ≠ 10 by omega,weight])
  have e₆ := Eval.binary .add (m:=v) r₂₂ r₂₂ r₃ last.data
    (by simp [Bin.apply,v,u,z,y,x,write,one] <;> omega)
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq e₆)))),?_,?_,?_,write_same ..,?_⟩
  · simp [v,u,z,y,x,write]
  · simp [v,u,z,write]
  · simp [v,write]
  · intro j hj ne
    simp [v,u,z,y,x,write,ne,show j ≠ 12 by omega,show j ≠ 11 by omega,show j ≠ 10 by omega]

def update : Cmd :=
  .seq (.op (.load 16 15))
  (.seq (.op (.add 16 16 12))
  (.seq (.op (.store 15 16))
        (.op (.sub 23 23 3))))

theorem update_eval (dst : m 15 = b) (weight : m 12 = delta)
    (rem : m 23 = ↑(r+1 : Nat)) (one : m 3 = 1)
    (lo : 80 ≤ b) (last : Addr H W b) (ctr : Addr H W r)
    (old : Data W (m b)) (sum : Data W (m b + delta)) :
    ∃ t, Eval H W update m t 4 ∧ t 23 = r ∧ t b = m b + delta ∧
      (∀ j, j < 10 ∨ 19 < j → j ≠ 23 → j ≠ b → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 23) : Addr H W j := last.down (by omega)
  have r₁₅ := reg 15 (by decide)
  have r₁₆ := reg 16 (by decide)
  have r₂₃ := reg 23 (by decide)
  let x := write m 16 (m b)
  let y := write x 16 (m b + delta)
  let z := write y b (m b + delta)
  have e₁ := Eval.load r₁₆ r₁₅ last old dst rfl
  have e₂ := Eval.binary .add (m:=x) r₁₆ r₁₆ (reg 12 (by decide)) sum
    (by simp [Bin.apply,x,write,weight])
  have e₃ := Eval.store (m:=y) r₁₅ r₁₆ last sum (by simp [y,x,write,dst]) (write_same ..)
  have e₄ := Eval.binary .sub (m:=z) r₂₃ r₂₃ (reg 3 (by decide)) ctr.data
    (by simp [Bin.apply,z,y,x,write,show 23 ≠ b by omega,show 3 ≠ b by omega,rem,one])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq e₄)),write_same ..,?_,?_⟩
  · simp [z,write,show b ≠ 23 by omega]
  · intro j hj ne out
    simp [z,y,x,write,ne,out,show j ≠ 16 by omega]

end MSSC.RAM.Flow.HistK
