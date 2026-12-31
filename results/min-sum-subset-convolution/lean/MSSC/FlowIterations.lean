import MSSC.FlowProgram

/-! Each group of iterations returns to the loop guard without
reading it again. -/
namespace MSSC.RAM.Flow

inductive Iter (H W i z : Nat) (body : Cmd) : Mem → Mem → Nat → Prop where
  | empty (m : Mem) : Iter H W i z body m m 0
  | more {m t u : Mem} {k l : Nat} (reg : Addr H W i) (yes : 0 < m i)
      (ev : Eval H W body m t k) (ret : Addr H W z) (back : t z ≤ 0)
      (tail : Iter H W i z body t u l) : Iter H W i z body m u (1+k+1+l)

variable {H W i z k l : Nat} {body : Cmd} {m t u : Mem}

theorem Iter.single (reg : Addr H W i) (yes : 0 < m i)
    (ev : Eval H W body m t k) (ret : Addr H W z) (back : t z ≤ 0) :
    Iter H W i z body m t (1+k+1) :=
  .more reg yes ev ret back (.empty _)

theorem Iter.trans (a : Iter H W i z body m t k) (b : Iter H W i z body t u l) :
    Iter H W i z body m u (k+l) := by
  induction a with
  | empty => rw [Nat.zero_add]; exact b
  | more reg yes ev ret back _ ih =>
    rw [Nat.add_assoc]
    exact .more reg yes ev ret back (ih b)

theorem Iter.finish (a : Iter H W i z body m t k) (reg : Addr H W i) (stop : t i ≤ 0) :
    Eval H W (.loop i z body) m t (k+1) := by
  induction a with
  | empty => exact .done reg stop
  | more yesreg yes ev ret back _ ih =>
    rw [Nat.add_assoc]
    exact .again yesreg yes ev ret back (ih stop)

end MSSC.RAM.Flow
