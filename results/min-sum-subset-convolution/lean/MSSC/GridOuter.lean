import MSSC.SweepCore

/-! Read an outer pair and reset the inner cursor and count before
scanning the inner sequence. -/
namespace MSSC.RAM.Flow.GridK

variable {H W a b r k u v : Nat} {m : Mem}

def outer : Cmd :=
  .seq (.op (.load 16 11))
  (.seq (.op (.add 11 11 3))
  (.seq (.op (.load 17 11))
  (.seq (.op (.add 11 11 3))
  (.seq (.op (.sub 12 12 3))
  (.seq (.op (.add 18 13 2)) (.op (.add 19 14 2)))))))

theorem outer_eval (ptr : m 11 = a) (rem : m 12 = ↑(r+1 : Nat)) (inner : m 13 = b)
    (count : m 14 = k) (zero : m 2 = 0) (one : m 3 = 1)
    (fst : m a = u) (snd : m (a+1) = v) (lo : 80 ≤ a)
    (last : Addr H W (a+2)) (far : Addr H W (b+2*k))
    (fit : Data W (u : Int)) (data : Data W (v : Int)) (len : Data W (r : Int)) :
    ∃ t, Eval H W outer m t 7 ∧ t 11 = ↑(a+2 : Nat) ∧ t 12 = r ∧ t 16 = u ∧
      t 17 = v ∧ t 18 = b ∧ t 19 = k ∧
      ∀ l, l ≠ 11 → l ≠ 12 → (l < 16 ∨ 19 < l) → t l = m l := by
  have reg (j : Nat) (hj : j ≤ 19) : Addr H W j := last.down (by omega)
  have r₂ := reg 2 (by decide)
  have r₃ := reg 3 (by decide)
  have r₁₁ := reg 11 (by decide)
  have r₁₂ := reg 12 (by decide)
  have next := last.down (j:=a+1) (by omega)
  let t₁ := write m 16 u
  let t₂ := write t₁ 11 (a+1 : Nat)
  let t₃ := write t₂ 17 v
  let t₄ := write t₃ 11 (a+2 : Nat)
  let t₅ := write t₄ 12 r
  let t₆ := write t₅ 18 b
  have e₁ := Eval.load (reg 16 (by decide)) r₁₁ (last.down (by omega)) fit ptr fst
  have e₂ := Eval.binary .add (m:=t₁) r₁₁ r₁₁ r₃ next.data
    (by simp [t₁,write,Bin.apply,ptr,one])
  have e₃ := Eval.load (m:=t₂) (reg 17 (by decide)) r₁₁ next data (write_same ..)
    (by simp [t₂,t₁,write,show a+1 ≠ 11 by omega,show a+1 ≠ 16 by omega,snd])
  have e₄ := Eval.binary .add (m:=t₃) r₁₁ r₁₁ r₃ last.data
    (by simp [Bin.apply,t₃,t₂,t₁,write,one] <;> omega)
  have e₅ := Eval.binary .sub (m:=t₄) r₁₂ r₁₂ r₃ len
    (by simp [Bin.apply,t₄,t₃,t₂,t₁,write,rem,one])
  have e₆ := Eval.binary .add (m:=t₅) (reg 18 (by decide)) (reg 13 (by decide)) r₂
    (far.down (j:=b) (by omega)).data (by simp [Bin.apply,t₅,t₄,t₃,t₂,t₁,write,inner,zero])
  have e₇ := Eval.binary .add (m:=t₆) (reg 19 (by decide)) (reg 14 (by decide)) r₂
    (far.down (j:=k) (by omega)).data (by simp [Bin.apply,t₆,t₅,t₄,t₃,t₂,t₁,write,count,zero])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq e₇))))),
    ?_,?_,?_,?_,?_,write_same ..,?_⟩
  · simp [t₆,t₅,t₄,write]
  · simp [t₆,t₅,write]
  · simp [t₆,t₅,t₄,t₃,t₂,t₁,write]
  · simp [t₆,t₅,t₄,t₃,write]
  · simp [t₆,write]
  · intro l ne neq away
    simp [t₆,t₅,t₄,t₃,t₂,t₁,write,ne,neq,show l ≠ 16 by omega,show l ≠ 17 by omega,
      show l ≠ 18 by omega,show l ≠ 19 by omega]

end MSSC.RAM.Flow.GridK
