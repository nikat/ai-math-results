import HeapBounds.AdaptiveJoint
import HeapBounds.AdaptiveStable

namespace HeapBounds.Truncation.Concrete.Count.Adaptive
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! High-only words reduce to the two marginal prices of an eligible
draw. The normalization is shared by the control and the adaptive rule. -/
open High

def run (k : ℕ) (x : thirtyOne.Known) := up k (.inl x)

def A (k : ℕ) := first5.eval fun t => run k t.1
def B (k : ℕ) := first5.eval fun t => run k t.2

theorem A_mass (k : ℕ) (h : 0 < total) :
    A k * total = mass (run k) one := by simpa [A,one] using product (run k) one h

theorem B_mass (k : ℕ) (h : 0 < total) :
    B k * total = mass one (run k) := by simpa [B,one] using product one (run k) h

theorem riseA (n : ℕ) : A (n+1) = A 1 + n*(A 2-A 1) := by
  have e (t : thirtyOne.Pair) : run (n+1) t.1 = run 1 t.1 + n * (run 2 t.1 - run 1 t.1) :=
    step_fee _ n
  rw [A,funext e,Dist.add,Dist.mul,Dist.sub]
  rfl

theorem riseB (n : ℕ) : B (n+1) = B 1 + n*(B 2-B 1) := by
  have e (t : thirtyOne.Pair) : run (n+1) t.2 = run 1 t.2 + n * (run 2 t.2 - run 1 t.2) :=
    step_fee _ n
  rw [B,funext e,Dist.add,Dist.mul,Dist.sub]
  rfl

theorem control (n : ℕ) : plainCost (thirtyOne.initial first5 false) (word n) =
    n + A n + B 0 := by
  change first5.eval (fun t => price n (dir (.inl t.1) (.inl t.2))) = _
  simp only [price_dir,Dist.add,Dist.const]
  rfl

theorem adaptive (n : ℕ) : plainCost (thirtyOne.initial first5 true) (word n) =
    (30*(n + A n + B 0)+31*(2*n+B n + A 0))/61 := by
  change first5.eval (fun t => (Prob.ratio 30 61 (by decide)).combine
    (price n (High.guard false t.1 (.inl t.2))) (price n (High.guard true t.2 (.inl t.1)))) = _
  simp only [price_guard,Prob.combine,Prob.ratio,Dist.add,Dist.mul,Dist.const]
  simp only [A,B,run,up,Level.bit,ite_true,Bool.false_eq_true,ite_false]
  push_cast
  ring

end
end HeapBounds.Truncation.Concrete.Count.Adaptive
