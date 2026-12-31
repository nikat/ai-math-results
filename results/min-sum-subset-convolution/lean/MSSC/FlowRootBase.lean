import MSSC.FlowStep
import MSSC.KronWidth

/-! Scratch registers are the odd addresses in the packed bank.
Register 9 carries the nonnegative input. Register 11 receives its root.
Registers 3, 5 and 7 hold the constants 0, 1 and 2. -/
namespace MSSC.RAM.Flow.Root

structure Inv (m : Mem) (q a b : Nat) : Prop where
  zero : m 3 = 0
  one : m 5 = 1
  two : m 7 = 2
  arg : m 9 = q
  low : m 11 = a
  high : m 13 = b
  diff : m 15 = (b : Int) - a - 1

def Same (m t : Mem) :=
  ∀ j : Nat, j ≠ 11 → j ≠ 13 → j ≠ 15 → j ≠ 17 → j ≠ 19 → t j = m j

def condition : Cmd := .seq (.op (.sub 15 13 11)) (.op (.sub 15 15 5))

def init : Cmd := .seq (.op (.literal 11 0)) (.seq (.op (.add 13 9 5)) condition)

def body : Cmd :=
  .seq (.op (.add 17 11 13))
  (.seq (.op (.div 17 17 7))
  (.seq (.op (.mul 19 17 17))
  (.seq (.op (.sub 19 19 9))
  (.seq (.branch 19 3 (.op (.add 13 17 3)) (.op (.add 11 17 3)))
    condition))))

def code : Cmd := .seq init (.loop 15 3 body)

end MSSC.RAM.Flow.Root
