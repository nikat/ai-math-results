import MSSC.FoldCore

/-! A single scratch allocation suffices for every rank word.
The control registers occupy cells below 80. -/
namespace MSSC.RAM.Flow.RingK
open SliceK FoldK

variable {H W a b c d x y z v R V N Q i r k w u n : Nat} {m t : Mem}

structure Scratch (H W x y z v V : Nat) : Prop where
  free : Quartet H W x y z v V
  start : 80 ≤ x
  xy : x+2*V ≤ y
  yz : y+2*V ≤ z
  zv : z+2*V ≤ v

def Pointers (x y z v : Nat) (m : Mem) :=
  m 64 = x ∧ m 65 = y ∧ m 66 = z ∧ m 67 = v

abbrev Cell (j : Nat) := reserved j ∧ j ≠ 70

instance (i : Nat) : Decidable (Cell i) := by
  unfold Cell reserved
  infer_instance

def Outside (x v V j : Nat) := j < x ∨ v+2*V ≤ j

theorem Scratch.low (h : Scratch H W x y z v V) : 80 ≤ y ∧ 80 ≤ z ∧ 80 ≤ v := by
  have := h.start
  have := h.xy
  have := h.yz
  have := h.zv
  omega

theorem Scratch.regs (h : Scratch H W x y z v V) : Addr H W 79 :=
  h.free.left.last.down (by have := h.start; omega)

theorem Scratch.away (h : Scratch H W x y z v V) {j : Nat}
    (away : Outside x v V j) : Clear x y z v V j := by
  have := h.xy
  have := h.yz
  have := h.zv
  unfold Clear
  unfold Outside at away
  omega

def rowCost (u Q k : Nat) := FoldK.kernelCost u Q k + 21*Q + 30

def rowWidth (u Q k w : Nat) := max (FoldK.kernelWidth u Q k w) (2*k+2*w+2)

theorem fits_scratch (digit : 0 < u) (cap : block u Q ≤ V) : Q ≤ V :=
  Nat.le_trans (Cyclic.depth_fits digit Q)
    (Nat.le_trans (Nat.pow_le_pow_left (Cyclic.size_ge _) _) cap)

end MSSC.RAM.Flow.RingK
