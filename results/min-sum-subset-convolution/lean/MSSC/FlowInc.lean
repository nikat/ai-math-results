import MSSC.FlowStep
import MSSC.FlowDigits

/-! A fixed-cost update of one prefix sum from its two tag counts. -/
namespace MSSC.RAM.Flow.Refine

/-- Padding the positive first branch with two additions of zero
makes every path take four steps, including jumps. -/
def addBit : Cmd :=
  .branch 7 2
    (.seq (.op (.add 6 6 2)) (.op (.add 6 6 2)))
    (.branch 10 2 (.op (.add 6 6 3))
      (.seq (.op (.add 6 6 3)) (.op (.add 6 6 3))))

private theorem twice (m : Mem) (x y : Int) :
    write (write m 6 x) 6 y = write m 6 y := by
  funext j
  by_cases hj : j = 6 <;> simp [write,hj]

theorem addBit_eval {H W : Nat} {m : Mem}
    (reg : Addr H W 10) (z : m 2 = 0) (o : m 3 = 1)
    (ok : ∀ b : Int, 0 ≤ b → b ≤ 2 → Data W (m 6+b)) :
    Eval H W addBit m (write m 6 (m 6 + inc (m 7) (m 10))) 4 := by
  have a₂ : Addr H W 2 := reg.down (by decide)
  have a₃ : Addr H W 3 := reg.down (by decide)
  have a₆ : Addr H W 6 := reg.down (by decide)
  have a₇ : Addr H W 7 := reg.down (by decide)
  have ret (x : Int) : write m 6 x 2 ≤ 0 := by simp [write,z]
  rw [addBit,inc]
  by_cases x : 0 < m 7
  · rw [ite_eq_left x]
    have fst := Eval.binary .add (m:=m) a₆ a₆ a₂ (ok 0 (by decide) (by decide))
      (by rw [Bin.apply,z])
    have snd := Eval.binary .add (m:=write m 6 (m 6+0)) a₆ a₆ a₂
      (ok 0 (by decide) (by decide)) (by simp [Bin.apply,write,z])
    rw [twice] at snd
    exact .thenPos a₇ x (fst.seq snd) a₂ (ret _)
  · rw [ite_eq_right x]
    refine .elseNonpos (k:=3) a₇ (Int.not_lt.mp x) ?_
    have fst := Eval.binary .add (m:=m) a₆ a₆ a₃ (ok 1 (by decide) (by decide))
      (by rw [Bin.apply,o])
    by_cases y : 0 < m 10
    · rw [ite_eq_left y]
      exact .thenPos reg y fst a₂ (ret _)
    · rw [ite_eq_right y]
      have snd := Eval.binary .add (m:=write m 6 (m 6+1)) a₆ a₆ a₃
        (ok 2 (by decide) (by decide)) (by simp [Bin.apply,write,o]; omega)
      rw [twice] at snd
      exact .elseNonpos reg (Int.not_lt.mp y) (fst.seq snd)

/-- Read a triple of consecutive cells and replace its first entry by
twice the old sum plus the least available tag. -/
def readBit : Cmd :=
  .seq (.op (.load 6 5))
    (.seq (.op (.add 6 6 6))
    (.seq (.op (.add 7 5 3))
    (.seq (.op (.load 7 7))
    (.seq (.op (.add 10 5 11))
    (.seq (.op (.load 10 10))
    (.seq addBit (.op (.store 5 6))))))))

theorem readBit_eval {H W ptr : Nat} {m : Mem} (far : 12 < ptr)
    (last : Addr H W (ptr+2)) (z : m 2 = 0) (o : m 3 = 1) (two : m 11 = 2)
    (dest : m 5 = ptr) (data : ∀ j : Nat, j ≤ 2 → Data W (m (ptr+j)))
    (ok : ∀ b : Int, 0 ≤ b → b ≤ 2 → Data W (2*m ptr+b)) :
    ∃ t, Eval H W readBit m t 11 ∧
      t ptr = 2*m ptr + inc (m (ptr+1)) (m (ptr+2)) ∧
      ∀ i, i ≠ 6 → i ≠ 7 → i ≠ 10 → i ≠ ptr → t i = m i := by
  have a₃ : Addr H W 3 := last.down (by omega)
  have a₅ : Addr H W 5 := last.down (by omega)
  have a₆ : Addr H W 6 := last.down (by omega)
  have a₇ : Addr H W 7 := last.down (by omega)
  have a₁₀ : Addr H W 10 := last.down (by omega)
  have a₁₁ : Addr H W 11 := last.down (by omega)
  have ap : Addr H W ptr := last.down (by omega)
  have aq : Addr H W (ptr+1) := last.down (by omega)
  have e₁ := Eval.load (m:=m) a₆ a₅ ap (data 0 (by decide)) dest rfl
  let m₁ := write m 6 (m ptr)
  have dbl : Data W (2*m ptr) := by simpa using ok 0 (by decide) (by decide)
  have e₂ := Eval.binary .add (m:=m₁) a₆ a₆ a₆ dbl (by simp [Bin.apply,m₁]; omega)
  let m₂ := write m₁ 6 (2*m ptr)
  have e₃ := Eval.binary .add (m:=m₂) a₇ a₅ a₃ aq.data
    (by simp [Bin.apply,m₂,m₁,write,dest,o])
  let m₃ := write m₂ 7 ((ptr+1 : Nat) : Int)
  have e₄ := Eval.load (m:=m₃) a₇ a₇ aq (data 1 (by decide)) (by simp [m₃])
    (by simp [m₃,m₂,m₁,write,show ptr+1 ≠ 7 by omega,show ptr+1 ≠ 6 by omega])
  let m₄ := write m₃ 7 (m (ptr+1))
  have e₅ := Eval.binary .add (m:=m₄) a₁₀ a₅ a₁₁ last.data
    (by simp [Bin.apply,m₄,m₃,m₂,m₁,write,dest,two])
  let m₅ := write m₄ 10 ((ptr+2 : Nat) : Int)
  have e₆ := Eval.load (m:=m₅) a₁₀ a₁₀ last (data 2 (by decide)) (by simp [m₅])
    (by simp [m₅,m₄,m₃,m₂,m₁,write,show ptr+2 ≠ 10 by omega,show ptr+2 ≠ 7 by omega,
      show ptr+2 ≠ 6 by omega])
  let m₆ := write m₅ 10 (m (ptr+2))
  have value : m₆ 6 = 2*m ptr := by simp [m₆,m₅,m₄,m₃,m₂,write]
  have x : m₆ 7 = m (ptr+1) := by simp [m₆,m₅,m₄,write]
  have y : m₆ 10 = m (ptr+2) := by simp [m₆]
  have e₇ := addBit_eval (m:=m₆) a₁₀
    (by simp [m₆,m₅,m₄,m₃,m₂,m₁,write,z])
    (by simp [m₆,m₅,m₄,m₃,m₂,m₁,write,o]) (by rw [value]; exact ok)
  rw [value,x,y] at e₇
  let b := inc (m (ptr+1)) (m (ptr+2))
  have db : Data W (2*m ptr + b) := by
    apply ok <;> unfold b inc <;> split <;> (try split) <;> decide
  let m₇ := write m₆ 6 (2*m ptr+b)
  have e₈ := Eval.store (m:=m₇) a₅ a₆ ap db
    (by simp [m₇,m₆,m₅,m₄,m₃,m₂,m₁,write,dest]) (by simp [m₇])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq e₈)))))),write_same ..,?_⟩
  intro i h₆ h₇ h₁₀ hp
  simp [m₇,m₆,m₅,m₄,m₃,m₂,m₁,write,h₆,h₇,h₁₀,hp]

end MSSC.RAM.Flow.Refine
