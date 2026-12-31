import MSSC.CollectCore

/-! Seven register values spill to the words immediately preceding
the dense workspace. This area is outside both input streams. -/
namespace MSSC.RAM.Flow.BankK
open Kron RingK FoldK

variable {H W x V n u : Nat} {m t v : Mem}

structure Saved (v m : Mem) (x : Nat) : Prop where
  ptr : m (x-1) = v 24
  len : m (x-2) = v 25
  bits : m (x-3) = v 32
  left : m (x-4) = v 40
  right : m (x-5) = v 41
  target : m (x-6) = v 42
  power : m (x-7) = v 29

structure Fit (W : Nat) (v : Mem) : Prop where
  ptr : Data W (v 24)
  len : Data W (v 25)
  bits : Data W (v 32)
  left : Data W (v 40)
  right : Data W (v 41)
  target : Data W (v 42)
  power : Data W (v 29)

def kept (j : Nat) :=
  j < 2 ∨ 4 ≤ j ∧ j < 10 ∨ j = 24 ∨ j = 25 ∨ j = 32 ∨ 40 ≤ j ∧ j ≤ 42 ∨
    j = 46 ∨ 49 ≤ j ∧ j < 64 ∨ 80 ≤ j

theorem Saved.change (rd : Saved v m x) (same : ∀ j, x-7 ≤ j → j < x → t j = m j)
    (start : 87 ≤ x) : Saved v t x := by
  constructor
  all_goals rw [same _ (by omega) (by omega)]
  all_goals first | exact rd.ptr | exact rd.len | exact rd.bits | exact rd.left |
    exact rd.right | exact rd.target | exact rd.power

end MSSC.RAM.Flow.BankK
