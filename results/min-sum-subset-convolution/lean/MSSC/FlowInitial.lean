import MSSC.FlowStep
import MSSC.Positive

/-!
The concrete input layout before the first instruction. Cells 0 and 1
hold n and β. Two adjacent input tables follow, and all later cells are
initially zero. The first 64 addresses fit the stated resource limits,
even when they overlap the input tables.
-/
namespace MSSC.RAM.Flow.Pack

theorem initial_left (n β : Nat) (f g : Table n) (x : Index n) :
    (initial n β f g).mem (2+x.val) = f x := by
  simp [initial,show 2+x.val ≠ 1 by omega,x.isLt]

theorem initial_right (n β : Nat) (f g : Table n) (x : Index n) :
    (initial n β f g).mem (2+2^n+x.val) = g x := by
  simp [initial,show 2+2^n+x.val ≠ 1 by omega,
    show 2+2^n+x.val-2 = 2^n+x.val by omega,
    show ¬ 2^n+x.val < 2^n by omega,x.isLt]

theorem initial_blank (n β : Nat) (f g : Table n) {i : Nat}
    (hi : 2 + 2*2^n ≤ i) : (initial n β f g).mem i = 0 := by
  simp only [initial]
  split
  · omega
  split
  · omega
  split
  · omega
  split
  · omega
  · rfl

private theorem bounded_abs {n β : Nat} {f : Table n} (hf : Bounded β f) (x : Index n) :
    (f x).natAbs ≤ 2^β := by
  have h := hf x
  rw [show (2:Int)^β = ↑((2:Nat)^β) by simp] at h
  omega

theorem initial_bound {n β : Nat} {f g : Table n} (hf : Bounded β f) (hg : Bounded β g)
    {i : Nat} (hi : 2 ≤ i) : ((initial n β f g).mem i).natAbs ≤ 2^β := by
  simp only [initial,ite_eq_right (show i ≠ 0 by omega),ite_eq_right (show i ≠ 1 by omega)]
  split
  · exact bounded_abs hf _
  split
  · exact bounded_abs hg _
  · exact Nat.zero_le _

theorem initial_at (n β : Nat) (f g : Table n) {H W : Nat}
    (high : 2 + 3*2^n ≤ H) (bits : n+β+10 ≤ W) :
    At H W 0 (initial n β f g).mem (initial n β f g) :=
  ⟨rfl,rfl,rfl,high,bits⟩

theorem initial_addr (n β : Nat) {H W : Nat}
    (high : 64 + 3*2^n ≤ H) (bits : n+β+10 ≤ W) {i : Nat}
    (small : i < 64 + 3*2^n) : Addr H W i := by
  refine ⟨Nat.le_trans small high,?_⟩
  by_cases z : i = 0
  · simp only [z,Nat.log2_zero]; omega
  have pos := Nat.two_pow_pos n
  have b : i < 2^(n+7) := by
    rw [Nat.pow_add]
    omega
  have h := (Nat.log2_lt z).mpr b
  omega

theorem regs (n β : Nat) {H W : Nat}
    (high : 64 + 3*2^n ≤ H) (bits : n+β+10 ≤ W) {i : Nat}
    (small : i < 64) : Addr H W i :=
  initial_addr n β high bits (by omega)

end MSSC.RAM.Flow.Pack
