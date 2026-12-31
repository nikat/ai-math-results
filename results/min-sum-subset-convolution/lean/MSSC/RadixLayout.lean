import MSSC.RadixPower
import MSSC.RadixPop

/-! Three passes share the same index register. The two source
arrays are followed by the two arrays for the union product. -/
namespace MSSC.RAM.Flow.Radix
open Butterfly

def work (n : Nat) := Scale.start n + 2*2^n

structure Base (n k : Nat) (m : Mem) : Prop where
  sz : m 0 = n
  z : m 2 = 0
  o : m 3 = 1
  two : m 4 = 2
  scale : m 5 = ↑(2*n+1 : Nat)
  spacing : m 6 = ↑(stride k)
  three : m 25 = 3
  base : m 32 = radix n

structure Pointers (n : Nat) (m : Mem) : Prop where
  len : m 38 = ↑(2^n : Nat)
  tape : m 40 = ↑(recordAddr n 0)
  f : m 41 = ↑(Scale.start n)
  g : m 42 = ↑(Scale.start n+2^n : Nat)
  low : m 43 = ↑(work n)
  high : m 44 = ↑(work n+2^n : Nat)

variable {n k H W : Nat} {m t : Mem}

theorem Base.frame (h : Base n k m)
    (same : ∀ j, j ≤ 6 ∨ j = 25 ∨ j = 32 → t j = m j) : Base n k t :=
  ⟨(same 0 (by omega)).trans h.sz,(same 2 (by omega)).trans h.z,
    (same 3 (by omega)).trans h.o,(same 4 (by omega)).trans h.two,
    (same 5 (by omega)).trans h.scale,(same 6 (by omega)).trans h.spacing,
    (same 25 (by omega)).trans h.three,(same 32 (by omega)).trans h.base⟩

theorem Pointers.frame (h : Pointers n m)
    (same : ∀ j, 38 ≤ j → j ≤ 44 → t j = m j) : Pointers n t :=
  ⟨(same 38 (by omega) (by omega)).trans h.len,(same 40 (by omega) (by omega)).trans h.tape,
    (same 41 (by omega) (by omega)).trans h.f,(same 42 (by omega) (by omega)).trans h.g,
    (same 43 (by omega) (by omega)).trans h.low,(same 44 (by omega) (by omega)).trans h.high⟩

theorem last_addr (n : Nat) (high : 256*2^n ≤ H) (bits : n+10 ≤ W) :
    Addr H W (work n+2^n+2^n) := by
  have limit : work n+2^n+2^n < 256*2^n := by
    have := Nat.two_pow_pos n
    unfold work Scale.start Pack.base
    omega
  have width : (work n+2^n+2^n).log2 < n+8 := by
    apply (Nat.log2_lt (by omega)).mpr
    rw [Nat.pow_add,Nat.mul_comm (2^n) (2^8),show 2^8 = 256 from rfl]
    exact limit
  exact ⟨Nat.le_trans limit high,by omega⟩

end MSSC.RAM.Flow.Radix
