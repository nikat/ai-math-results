import MSSC.EmitMath
import MSSC.FlowStep

/-! A client command receives one pair of payloads at a time. Its
invariant may depend on the entire sequence already visited, even
when only a small summary is stored. -/
namespace MSSC.RAM.Flow.OrderK
open List

variable {H W w a b c r i j N T : Nat} {m s t : Mem}
  {act : Cmd} {ds expected : List Report} {ps : List Int} {x y : Int}
  {R : Mem → List Report → Prop} {work : Nat → Prop}

def Away (b N j : Nat) := j < b ∨ b+N ≤ j

def Untouched (b N : Nat) (m t : Mem) :=
  ∀ j, j < 13 ∨ 26 < j → Away b N j → t j = m j

def Preserved (work : Nat → Prop) (b N : Nat) (m t : Mem) :=
  ∀ j, j < 13 ∨ 26 < j → Away b N j → ¬work j → t j = m j

structure Visitor (act : Cmd) (H W T b N : Nat) (work : Nat → Prop)
    (R : Mem → List Report → Prop) (expected : List Report) : Prop where
  reserved : ∀ j, work j → 33 < j ∧ Away b N j
  stable : ∀ {m t ds}, R m ds → Untouched b N m t → R t ds
  visit : ∀ {m ds x y}, R m ds → m 2 = 0 → m 3 = 1 → m 15 = x → m 14 = y →
    (ds ++ [(x,y)]) <+: expected →
    ∃ t l, l ≤ T ∧ Eval H W act m t l ∧ R t (ds ++ [(x,y)]) ∧
      (∀ j, ¬work j → t j = m j)

theorem Preserved.trans (h : Preserved work b N m s) (k : Preserved work b N s t) :
    Preserved work b N m t :=
  fun j hj away no => (k j hj away no).trans (h j hj away no)

theorem Untouched.save (h : Untouched b N m s) : Preserved work b N m s :=
  fun j hj away _ => h j hj away

end MSSC.RAM.Flow.OrderK
