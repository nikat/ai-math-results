import MSSC.ChunkContract
import MSSC.ChunkSpace

/-! Test twice the difference between the number of buffered
reports and the number of labels. A tie leaves the buffer intact. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Tier AxisK

variable {n β k q Q d b H W r a y B price : Nat} {f g h : Table n} {m t : Mem}
    {s : Plan n} {c : Cmd}

variable {L C : Nat}

def inspect : Cmd :=
  .seq (.op (.sub 11 49 3))
  (.seq (.op (.load 11 11))
  (.seq (.op (.sub 12 55 11))
  (.seq (.op (.literal 13 4))
  (.seq (.op (.sub 13 11 13))
  (.seq (.op (.load 13 13))
  (.seq (.op (.sub 12 12 13))
        (.op (.sub 12 12 13))))))))

theorem inspect_eval (base : m 49 = d) (one : m 3 = 1)
    (src : m (d-1) = y) (count : m (y-4) = L) (stop : m 55 = ↑(y+2*C : Nat))
    (low : 135 ≤ y) (small : 2*L ≤ d) (sep : y+2*C ≤ d-6) (last : Addr H W d) :
    ∃ t, Eval H W inspect m t 8 ∧ (0 < t 12 ↔ L < C) ∧
      (∀ j, j < 11 ∨ 13 < j → t j = m j) := by
  have reg (i : Nat) (hi : i ≤ 55) : Addr H W i := last.down (by omega)
  have a₁ := reg 11 (by decide)
  have a₂ := reg 12 (by decide)
  have a₃ := reg 13 (by decide)
  let u₁ := write m 11 (d-1 : Nat)
  let u₂ := write u₁ 11 y
  let u₃ := write u₂ 12 (2*C : Nat)
  let u₄ := write u₃ 13 4
  let u₅ := write u₄ 13 (y-4 : Nat)
  let u₆ := write u₅ 13 L
  let u₇ := write u₆ 12 (2*(C : Int)-L)
  let u₈ := write u₇ 12 (2*(C : Int)-L-L)
  have e₁ := Eval.binary .sub (m:=m) a₁ (reg 49 (by decide)) (reg 3 (by decide))
    (last.down (j:=d-1) (by omega)).data (by simp [Bin.apply,base,one]; omega)
  have e₂ := Eval.load (m:=u₁) a₁ a₁ (last.down (j:=d-1) (by omega))
    (last.down (j:=y) (by omega)).data (write_same ..) ((write_other (by omega) _ _).trans src)
  have e₃ := Eval.binary .sub (m:=u₂) a₂ (reg 55 (by decide)) a₁
    (last.down (j:=2*C) (by omega)).data (by simp [Bin.apply,u₂,u₁,write,stop] <;> omega)
  have e₄ : Eval H W (.op (.literal 13 4)) u₃ u₄ 1 := .op (.literal a₃ (reg 4 (by decide)).data)
  have e₅ := Eval.binary .sub (m:=u₄) a₃ a₁ a₃ (last.down (j:=y-4) (by omega)).data
    (by simp [Bin.apply,u₄,u₃,u₂,write]; omega)
  have e₆ := Eval.load (m:=u₅) a₃ a₃ (last.down (j:=y-4) (by omega))
    (last.down (j:=L) (by omega)).data (write_same ..)
    (by simp [u₅,u₄,u₃,u₂,u₁,write,show y-4 ≠ 11 by omega,show y-4 ≠ 12 by omega,
      show y-4 ≠ 13 by omega,count])
  have e₇ := Eval.binary .sub (m:=u₆) a₂ a₂ a₃
    (show Data W (2*(C : Int)-L) from
      (last.down (j:=(2*(C : Int)-L).natAbs) (by omega)).width)
    (by simp [Bin.apply,u₆,u₅,u₄,u₃,write])
  have e₈ := Eval.binary .sub (m:=u₇) a₂ a₂ a₃
    (show Data W (2*(C : Int)-L-L) from
      (last.down (j:=(2*(C : Int)-L-L).natAbs) (by omega)).width)
    (by simp [Bin.apply,u₇,u₆,write])
  refine ⟨u₈,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq e₈)))))),?_,?_⟩
  · rw [show u₈ 12 = 2*(C : Int)-L-L from write_same ..]
    omega
  · intro j hj
    simp [u₈,u₇,u₆,u₅,u₄,u₃,u₂,u₁,write,
      show j ≠ 11 by omega,show j ≠ 12 by omega,show j ≠ 13 by omega]

end MSSC.RAM.Flow.ChunkK
