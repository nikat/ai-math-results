import MSSC.ButterflyRestart
import MSSC.ButterflyMultiply
import MSSC.UnionProduct

/-! Two contiguous arrays, two forward transforms, a pointwise
product and an inverse transform. The high array receives the result
and the low array retains its own zeta transform. -/
namespace MSSC.RAM.Flow.Butterfly
open Suffix

def convolve : Cmd :=
  .seq (transform .add)
    (.seq (restart 12)
    (.seq (transform .add)
    (.seq multiply
    (.seq (restart 2) (transform .sub)))))

def productSteps (n : Nat) := 3*steps n 0+9*2^n+12

def Untouched (j : Nat) := j < 10 ∨ j = 14 ∨ j = 15 ∨ 22 < j

variable {n w v p H W : Nat} {x y : Cube n} {m : Mem}

theorem convolve_eval (hx : Holds m (p+2^n) x) (hy : Holds m p y)
    (sx : Small w x) (sy : Small v y)
    (reg : Regs m p n 0) (dim : m 15 = n)
    (far : 64 ≤ p) (last : Addr H W (p+2^n+2^n)) (bits : 3*n+w+v+2 ≤ W) :
    ∃ t, Eval H W convolve m t (productSteps n) ∧ Regs t (p+2^n) 0 n ∧
      Holds t (p+2^n) (x.convolve y) ∧ Holds t p y.zeta ∧
      (∀ j, Untouched j → (j < p ∨ p+2^n+2^n ≤ j) → t j = m j) := by
  have pos := Nat.two_pow_pos n
  have far' : 64 ≤ p+2^n := by omega
  obtain ⟨s,low,done,yl,k₁⟩ := transform_eval add_linear sy hy reg far
    (last.down (by omega)) (by omega)
  have sz : s 15 = n := (k₁ _ (by unfold Fixed; omega) (by omega)).trans dim
  have next : s 10+s 12 = ↑(p+2^n : Nat) := by rw [done.base,done.size]; simp
  obtain ⟨u,r₁,ready,k₂⟩ := restart_eval done sz next (last.down (by omega)) far' last
  have xu : Holds u (p+2^n) x :=
    hx.frame (fun j hj _ => (k₂ _ (by omega)).trans (k₁ j (by unfold Fixed; omega) (by omega)))
  obtain ⟨a,high,done₂,xh,k₃⟩ := transform_eval add_linear sx xu ready far' last (by omega)
  have ya : Holds a p y.zeta := yl.frame
    (fun j hj lt => (k₃ _ (by unfold Fixed; omega) (by omega)).trans (k₂ j (by omega)))
  have xbound : Small (n+w) x.zeta := Kron.transform_bound _ Int.natAbs_add_le _ sx
  have ybound : Small (n+v) y.zeta := Kron.transform_bound _ Int.natAbs_add_le _ sy
  obtain ⟨b,mul,done₃,values,k₄⟩ := multiply_eval xh ya xbound ybound done₂ far last (by omega)
  have bn : b 15 = n := by
    rw [k₄ _ (by omega) (by omega),k₃ _ (by unfold Fixed; omega) (by omega),k₂ _ (by omega),sz]
  have back : b 10 + b 2 = ↑(p+2^n : Nat) := by rw [done₃.base,done₃.z,Int.add_zero]
  obtain ⟨c,r₂,ready₂,k₅⟩ := restart_eval done₃ bn back (last.down (by omega)) far' last
  obtain ⟨t,inv,done₄,output,k₆⟩ := transform_eval sub_linear (mul_small xbound ybound)
    (values.frame (t:=c) (fun j hj _ => k₅ _ (by omega))) ready₂ far' last (by omega)
  refine ⟨t,?_,done₄,output,?_,?_⟩
  · rw [show productSteps n =
      steps n 0+(4+(steps n 0+(9*2^n+4+(4+steps n 0)))) by unfold productSteps; omega]
    exact low.seq (r₁.seq (high.seq (mul.seq (r₂.seq inv))))
  · apply ya.frame
    intro j hj lt
    rw [k₆ _ (by unfold Fixed; omega) (by omega),k₅ _ (by omega),k₄ _ (by omega) (by omega)]
  · intro j hj away
    unfold Untouched at hj
    have fix : Fixed j := by unfold Fixed; omega
    rw [k₆ _ fix (by omega),k₅ _ (by omega),k₄ _ (by omega) (by omega),k₃ _ fix (by omega),
      k₂ _ (by omega),k₁ _ fix (by omega)]

end MSSC.RAM.Flow.Butterfly
