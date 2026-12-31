import MSSC.ButterflyStage
import MSSC.ButterflyCost

/-! A fixed loop over the levels of a cube. The algorithm computes
all subcubes of a given dimension consecutively in the same array. -/
namespace MSSC.RAM.Flow.Butterfly
open Suffix

variable {n r d p w H W : Nat} {m : Mem} {x : Cube n} {b : Bin}

def transform (b : Bin) : Cmd := .loop 11 2 (stage b)

theorem levels_eval (lin : Linear b) (dim : n = d+r)
    (small : Small w x) (arr : Holds m p (level b d x)) (reg : Regs m p r d)
    (far : 64 ≤ p) (last : Addr H W (p+2^n)) (bits : n+w+2 ≤ W) :
    ∃ t, Eval H W (transform b) m t (steps r d) ∧
      Regs t p 0 n ∧ Holds t p (Cube.transform b.apply x) ∧
      (∀ j, Fixed j → (j < p ∨ p+2^n ≤ j) → t j = m j) := by
  have guard : Addr H W 11 := last.down (Nat.le_trans (by omega : 11 ≤ p)
    (Nat.le_add_right ..))
  induction r generalizing d m with
  | zero =>
    have : d = n := by omega
    subst d
    rw [level_full] at arr
    exact ⟨_,.done guard (by rw [reg.count]; decide),reg,arr,fun _ _ _ => rfl⟩
  | succ r ih =>
    obtain ⟨s,ev,next,vals,keep⟩ := stage_eval lin (by omega) small arr reg far last bits
    obtain ⟨t,rest,done,output,save⟩ := ih (by omega) vals next
    refine ⟨_,?_,done,output,fun j hj out => (save j hj out).trans (keep j hj out)⟩
    rw [steps,show 8+2^r*(9*2^d+7) = 1+(6+2^r*(9*2^d+7))+1 by omega]
    exact .again guard (by rw [reg.count]; omega) ev (guard.down (by decide))
      (by rw [next.z]; decide) rest

theorem transform_eval (lin : Linear b) (small : Small w x) (arr : Holds m p x)
    (reg : Regs m p n 0) (far : 64 ≤ p) (last : Addr H W (p+2^n)) (bits : n+w+2 ≤ W) :
    ∃ t, Eval H W (transform b) m t (steps n 0) ∧
      Regs t p 0 n ∧ Holds t p (Cube.transform b.apply x) ∧
      (∀ j, Fixed j → (j < p ∨ p+2^n ≤ j) → t j = m j) :=
  levels_eval lin (Nat.zero_add n).symm small (by rw [level_zero]; exact arr) reg far last bits

theorem add_linear : Linear .add := Int.natAbs_add_le
theorem sub_linear : Linear .sub := Int.natAbs_sub_le

end MSSC.RAM.Flow.Butterfly
