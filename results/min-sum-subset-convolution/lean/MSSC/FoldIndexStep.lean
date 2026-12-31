import MSSC.CyclicCost
import MSSC.FlowStep

/-! The cyclic scatter reads an output word encoded in base 2r-1.
Each step removes its least significant digit and adds that digit
to a separate accumulator using the corresponding power of r. -/
namespace MSSC.RAM.Flow.FoldK

def keyStep : Cmd :=
  .seq (.op (.div 41 35 38))
  (.seq (.op (.mul 42 38 41))
  (.seq (.op (.sub 42 35 42))
  (.seq (.op (.mul 43 34 42))
  (.seq (.op (.add 33 33 43))
  (.seq (.op (.mul 34 34 37))
  (.seq (.op (.add 35 41 39))
        (.op (.sub 36 36 40))))))))

structure KeyRegs (m : Mem) (r i n acc place : Nat) : Prop where
  sum : m 33 = acc
  weight : m 34 = place
  index : m 35 = i
  count : m 36 = n
  radix : m 37 = r
  size : m 38 = Cyclic.size r
  z : m 39 = 0
  o : m 40 = 1

theorem keyStep_eval {r i n acc place a H W B : Nat} {m : Mem}
    (h : KeyRegs m r (Cyclic.size r*i+a) (n+1) acc place)
    (lt : a < Cyclic.size r) (reg : Addr H W 45)
    (fit : ∀ x : Nat, x ≤ B → Data W (x : Int))
    (idx : Cyclic.size r*i+a ≤ B) (cnt : n ≤ B)
    (out : acc+place*a ≤ B) (pow : place*r ≤ B) :
    ∃ t, Eval H W keyStep m t 8 ∧
      KeyRegs t r i n (acc+place*a) (place*r) ∧
      (∀ j, j < 33 ∨ 45 < j → t j = m j) := by
  have a₃₃ : Addr H W 33 := reg.down (by decide)
  have a₃₄ : Addr H W 34 := reg.down (by decide)
  have a₃₅ : Addr H W 35 := reg.down (by decide)
  have a₃₆ : Addr H W 36 := reg.down (by decide)
  have a₃₇ : Addr H W 37 := reg.down (by decide)
  have a₃₈ : Addr H W 38 := reg.down (by decide)
  have a₃₉ : Addr H W 39 := reg.down (by decide)
  have a₄₀ : Addr H W 40 := reg.down (by decide)
  have a₄₁ : Addr H W 41 := reg.down (by decide)
  have a₄₂ : Addr H W 42 := reg.down (by decide)
  have a₄₃ : Addr H W 43 := reg.down (by decide)
  have pos : 0 < Cyclic.size r := by omega
  have le := Nat.le_mul_of_pos_left i pos
  let s₁ := write m 41 i
  let s₂ := write s₁ 42 ((Cyclic.size r*i : Nat) : Int)
  let s₃ := write s₂ 42 a
  let s₄ := write s₃ 43 ((place*a : Nat) : Int)
  let s₅ := write s₄ 33 ((acc+place*a : Nat) : Int)
  let s₆ := write s₅ 34 ((place*r : Nat) : Int)
  let s₇ := write s₆ 35 i
  have e₁ := Eval.binary .div (m:=m) a₄₁ a₃₅ a₃₈ (fit i (by omega)) (by
    simp only [Bin.apply,h.index,h.size,←Int.natCast_ediv,Nat.mul_add_div pos,
      Nat.div_eq_of_lt lt,Nat.add_zero])
  have e₂ := Eval.binary .mul (m:=s₁) a₄₂ a₃₈ a₄₁ (fit (Cyclic.size r*i) (by omega))
    (by simp [Bin.apply,s₁,write,h.size])
  have e₃ := Eval.binary .sub (m:=s₂) a₄₂ a₃₅ a₄₂ (fit a (by omega))
    (by simp [Bin.apply,s₂,s₁,write,h.index]; omega)
  have e₄ := Eval.binary .mul (m:=s₃) a₄₃ a₃₄ a₄₂ (fit (place*a) (by omega))
    (by simp [Bin.apply,s₃,s₂,s₁,write,h.weight])
  have e₅ := Eval.binary .add (m:=s₄) a₃₃ a₃₃ a₄₃ (fit _ out)
    (by simp [Bin.apply,s₄,s₃,s₂,s₁,write,h.sum])
  have e₆ := Eval.binary .mul (m:=s₅) a₃₄ a₃₄ a₃₇ (fit _ pow)
    (by simp [Bin.apply,s₅,s₄,s₃,s₂,s₁,write,h.weight,h.radix])
  have e₇ := Eval.binary .add (m:=s₆) a₃₅ a₄₁ a₃₉ (fit i (by omega))
    (by simp [Bin.apply,s₆,s₅,s₄,s₃,s₂,s₁,write,h.z])
  have e₈ := Eval.binary .sub (m:=s₇) a₃₆ a₃₆ a₄₀ (fit _ cnt)
    (by simp [Bin.apply,s₇,s₆,s₅,s₄,s₃,s₂,s₁,write,h.count,h.o])
  have keep (j : Nat) (hj : j < 33 ∨ (37 ≤ j ∧ j ≤ 40) ∨ 45 < j) :
      write s₇ 36 n j = m j := by
    simp [s₇,s₆,s₅,s₄,s₃,s₂,s₁,write,show j ≠ 33 by omega,show j ≠ 34 by omega,
      show j ≠ 35 by omega,show j ≠ 36 by omega,show j ≠ 41 by omega,show j ≠ 42 by omega,
      show j ≠ 43 by omega]
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq e₈)))))),
    ⟨?_,?_,?_,write_same ..,(keep 37 (by omega)).trans h.radix,
    (keep 38 (by omega)).trans h.size,(keep 39 (by omega)).trans h.z,
    (keep 40 (by omega)).trans h.o⟩,fun j hj => keep j (by omega)⟩
  · simp [s₇,s₆,s₅,write]
  · simp [s₇,s₆,write]
  · simp [s₇,write]

end MSSC.RAM.Flow.FoldK
