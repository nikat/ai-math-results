import MSSC.FlowStep
import MSSC.SliceMath

/-! A rectangular sweep rotates the innermost letter to the
outermost position. Reserve space for the final pointer increment. -/
namespace MSSC.RAM.Flow.SliceK

variable {p q s d L H W k w i r : Nat} {m t v : Mem}
  {M : Kron.Matrix p q} {f : Nat → Int} {c : Cmd}

structure Room (H W s d L p q : Nat) : Prop where
  src : 64 ≤ s
  dst : 64 ≤ d
  last : Addr H W (s+p*L)
  far : Addr H W (d+(q+1)*L)
  sep : s+p*L ≤ d ∨ d+(q+1)*L ≤ s

def Tape (s N : Nat) (f : Nat → Int) (m : Mem) := ∀ i, i < N → m (s+i) = f i

structure Cursor (s d L p i r : Nat) (m : Mem) : Prop where
  zero : m 2 = 0
  one : m 3 = 1
  src : m 10 = ↑(s+p*i : Nat)
  dst : m 11 = ↑(d+i : Nat)
  stride : m 12 = L
  left : m 13 = r
  step : m 19 = p

def Unchanged (d N : Nat) (m t : Mem) :=
  ∀ j, j < 10 ∨ j = 12 ∨ 19 < j → j < d ∨ d+N ≤ j → t j = m j

theorem Unchanged.trans {N : Nat} (a : Unchanged d N m t) (b : Unchanged d N t v) :
    Unchanged d N m v :=
  fun j hj out => (b j hj out).trans (a j hj out)

def body (c : Cmd) : Cmd :=
  .seq (.op (.add 18 11 2)) (.seq c
  (.seq (.op (.add 10 10 19))
  (.seq (.op (.add 11 11 3)) (.op (.sub 13 13 3)))))

def sweep (p : Nat) (c : Cmd) : Cmd :=
  .seq (.op (.literal 19 p)) (.seq (.op (.add 13 12 2)) (.loop 13 2 (body c)))

theorem Unchanged.source (free : Room H W s d L p q)
    (fr : Unchanged d (q*L) m t) (src : Tape s (p*L) f m) :
    Tape s (p*L) f t := by
  intro j hj
  have := free.src
  have a := free.sep
  rw [Nat.succ_mul] at a
  exact (fr _ (by omega) (by omega)).trans (src j hj)

theorem column_lt (b : Fin q) (hi : i < L) : b.val*L+i < q*L := by
  have le := Nat.mul_le_mul_right L b.isLt
  rw [Nat.succ_mul] at le
  omega

end MSSC.RAM.Flow.SliceK
