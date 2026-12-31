import MSSC.SweepCore

/-! Combine one pair of inner offsets with the outer bases and
emit a histogram record containing the signed table entry. -/
namespace MSSC.RAM.Flow.GridK

variable {H W b r u v z i j : Nat} {val : Int} {m : Mem}

private def sample : Cmd :=
  .seq (.op (.load 20 18))
  (.seq (.op (.add 18 18 3))
  (.seq (.op (.load 21 18))
  (.seq (.op (.add 18 18 3))
  (.seq (.op (.sub 19 19 3))
  (.seq (.op (.add 20 16 20))
  (.seq (.op (.add 21 17 21))
        (.op (.load 21 21))))))))

private theorem sample_eval (ptr : m 18 = b) (rem : m 19 = ↑(r+1 : Nat))
    (row : m 16 = u) (addr : m 17 = v) (one : m 3 = 1)
    (fst : m b = i) (snd : m (b+1) = j) (read : m (v+j) = val)
    (lo : 80 ≤ b) (sep : b+2 ≤ z) (low : 80 ≤ v+j) (high : v+j < z)
    (far : Addr H W (z+3)) (fit : Data W ↑(u+i : Nat))
    (data : Data W val) (len : Data W (r : Int)) :
    ∃ t, Eval H W sample m t 8 ∧ t 18 = ↑(b+2 : Nat) ∧ t 19 = r ∧
      t 20 = ↑(u+i : Nat) ∧ t 21 = val ∧ (∀ l, l < 18 ∨ 21 < l → t l = m l) := by
  have reg (l : Nat) (hl : l ≤ 21) : Addr H W l := far.down (by omega)
  have inc := reg 3 (by decide)
  have src := reg 18 (by decide)
  have ctr := reg 19 (by decide)
  have rowReg := reg 20 (by decide)
  have dataReg := reg 21 (by decide)
  have src' := far.down (j:=b+1) (by omega)
  have cell := far.down (j:=v+j) (by omega)
  have di : Data W (i : Int) :=
    (Addr.down (H:=u+i+1) (i:=u+i) ⟨Nat.le_refl _,fit⟩ (Nat.le_add_left ..)).data
  let s₁ := write m 20 i
  let s₂ := write s₁ 18 (b+1 : Nat)
  let s₃ := write s₂ 21 j
  let s₄ := write s₃ 18 (b+2 : Nat)
  let s₅ := write s₄ 19 r
  let s₆ := write s₅ 20 (u+i : Nat)
  let s₇ := write s₆ 21 (v+j : Nat)
  have e₁ := Eval.load rowReg src (far.down (by omega)) di ptr fst
  have e₂ := Eval.binary .add (m:=s₁) src src inc src'.data
    (by simp [Bin.apply,s₁,write,ptr,one])
  have e₃ := Eval.load (m:=s₂) dataReg src src' (cell.down (j:=j) (by omega)).data
    (write_same ..) (by simp [s₂,s₁,write,show b+1 ≠ 18 by omega,show b+1 ≠ 20 by omega,snd])
  have e₄ := Eval.binary .add (m:=s₃) src src inc (far.down (j:=b+2) (by omega)).data
    (by simp [Bin.apply,s₃,s₂,s₁,write,one]; omega)
  have e₅ := Eval.binary .sub (m:=s₄) ctr ctr inc len
    (by simp [Bin.apply,s₄,s₃,s₂,s₁,write,rem,one])
  have e₆ := Eval.binary .add (m:=s₅) rowReg (reg 16 (by decide)) rowReg fit
    (by simp [Bin.apply,s₅,s₄,s₃,s₂,s₁,write,row])
  have e₇ := Eval.binary .add (m:=s₆) dataReg (reg 17 (by decide)) dataReg cell.data
    (by simp [Bin.apply,s₆,s₅,s₄,s₃,s₂,s₁,write,addr])
  have keep (l : Nat) (hl : l < 18 ∨ 21 < l) : s₇ l = m l := by
    simp [s₇,s₆,s₅,s₄,s₃,s₂,s₁,write,show l ≠ 18 by omega,show l ≠ 19 by omega,
      show l ≠ 20 by omega,show l ≠ 21 by omega]
  have e₈ := Eval.load (m:=s₇) dataReg dataReg cell data (write_same ..)
    ((keep (v+j) (by omega)).trans read)
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq e₈)))))),
    ?_,?_,?_,write_same ..,?_⟩
  · simp [s₇,s₆,s₅,s₄,write]
  · simp [s₇,s₆,s₅,write]
  · simp [s₇,s₆,write]
  · intro l hl
    exact (write_other (by omega) _ _).trans (keep l hl)

private def emit : Cmd :=
  .seq (.op (.store 15 20))
  (.seq (.op (.add 15 15 3))
  (.seq (.op (.store 15 21))
  (.seq (.op (.add 15 15 3))
  (.seq (.op (.store 15 3))
        (.op (.add 15 15 3))))))

private theorem emit_eval (out : m 15 = z) (one : m 3 = 1) (row : m 20 = i) (value : m 21 = val)
    (lo : 80 ≤ z) (far : Addr H W (z+3)) (fit : Data W (i : Int)) (data : Data W val) :
    ∃ t, Eval H W emit m t 6 ∧ t 15 = ↑(z+3 : Nat) ∧ t z = i ∧ t (z+1) = val ∧
      t (z+2) = 1 ∧ (∀ l, l ≠ 15 → l < z ∨ z+3 ≤ l → t l = m l) := by
  have reg (l : Nat) (hl : l ≤ 21) : Addr H W l := far.down (by omega)
  have inc := reg 3 (by decide)
  have dst := reg 15 (by decide)
  have a₁ := far.down (j:=z+1) (by omega)
  have a₂ := far.down (j:=z+2) (by omega)
  let s₁ := write m z i
  let s₂ := write s₁ 15 (z+1 : Nat)
  let s₃ := write s₂ (z+1) val
  let s₄ := write s₃ 15 (z+2 : Nat)
  let s₅ := write s₄ (z+2) 1
  have e₁ := Eval.store dst (reg 20 (by decide)) (far.down (by omega)) fit out row
  have e₂ := Eval.binary .add (m:=s₁) dst dst inc a₁.data
    (by simp [Bin.apply,s₁,write,show 15 ≠ z by omega,show 3 ≠ z by omega,out,one])
  have e₃ := Eval.store (m:=s₂) dst (reg 21 (by decide)) a₁ data (write_same ..)
    (by simp [s₂,s₁,write,show 21 ≠ z by omega,value])
  have unit : s₃ 3 = 1 :=
    by simp [s₃,s₂,s₁,write,show 3 ≠ z by omega,show 3 ≠ z+1 by omega,one]
  have e₄ := Eval.binary .add (m:=s₃) dst dst inc a₂.data
    (by rw [Bin.apply,unit]; simp [s₃,s₂,write,show 15 ≠ z+1 by omega]; omega)
  have e₅ := Eval.store (m:=s₄) dst inc a₂ (reg 1 (by decide)).data (write_same ..)
    (by simp [s₄,write,unit])
  have e₆ := Eval.binary .add (m:=s₅) dst dst inc far.data
    (by simp [Bin.apply,s₅,s₄,write,show 15 ≠ z+2 by omega,show 3 ≠ z+2 by omega,unit] <;> omega)
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq e₆)))),write_same ..,?_,?_,?_,?_⟩
  · simp [s₅,s₄,s₃,s₂,s₁,write,show z ≠ 15 by omega]
  · simp [s₅,s₄,s₃,write,show z+1 ≠ 15 by omega]
  · simp [s₅,write,show z+2 ≠ 15 by omega]
  · intro l ne away
    simp [s₅,s₄,s₃,s₂,s₁,write,ne,show l ≠ z by omega,show l ≠ z+1 by omega,
      show l ≠ z+2 by omega]

def point := Cmd.seq sample emit

theorem point_eval (ptr : m 18 = b) (rem : m 19 = ↑(r+1 : Nat))
    (row : m 16 = u) (addr : m 17 = v) (out : m 15 = z) (one : m 3 = 1)
    (fst : m b = i) (snd : m (b+1) = j) (read : m (v+j) = val)
    (lo : 80 ≤ b) (sep : b+2 ≤ z) (low : 80 ≤ v+j) (high : v+j < z)
    (far : Addr H W (z+3)) (fit : Data W ↑(u+i : Nat)) (data : Data W val) (len : Data W (r : Int)) :
    ∃ t, Eval H W point m t 14 ∧ t 18 = ↑(b+2 : Nat) ∧ t 19 = r ∧ t 15 = ↑(z+3 : Nat) ∧
      t z = ↑(u+i : Nat) ∧ t (z+1) = val ∧ t (z+2) = 1 ∧
      (∀ l, l ≠ 15 → l < 18 ∨ 21 < l → l < z ∨ z+3 ≤ l → t l = m l) := by
  obtain ⟨s,ev,next,left,key,payload,fr⟩ :=
    sample_eval ptr rem row addr one fst snd read lo sep low high far fit data len
  obtain ⟨t,run,stop,first,second,third,keep⟩ :=
    emit_eval ((fr 15 (by decide)).trans out) ((fr 3 (by decide)).trans one)
      key payload (by omega) far fit data
  exact ⟨t,ev.seq run,(keep 18 (by decide) (by omega)).trans next,
    (keep 19 (by decide) (by omega)).trans left,stop,first,second,third,
    fun l ne hl away => (keep l ne away).trans (fr l hl)⟩

end MSSC.RAM.Flow.GridK
