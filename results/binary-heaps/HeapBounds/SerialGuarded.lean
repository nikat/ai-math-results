import HeapBounds.SerialAlt
import HeapBounds.OpenGeneral

namespace HeapBounds.Truncation.Concrete.Count.Serial
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

def g0 (k : ℕ) : ℤ :=
  if k = 0 then 5178211138783869043 else 13970929608097036543 + 6634211046858900000*(k-1:ℤ)
def baseDen : ℤ := 1102719771044600625

theorem start_alt (k : ℕ) : (g0 k : ℝ) = baseDen * alt first5 k 0 := by
  rw [alt_cost]
  change _ = _ * plainCost (thirtyOne.initial first5 true) (Adaptive.Open.line 0 k)
  cases k with
  | zero =>
    rw [Adaptive.Open.end_guard]
    norm_num [baseDen,g0]
  | succ k =>
    rw [Adaptive.Open.long_guard]
    simp only [g0,Nat.succ_ne_zero,ite_false,baseDen]
    push_cast
    ring

theorem guarded_eq {v : Table} {d : ℤ} (h : Valid v d) (k : ℕ) (hk : k ≤ 2)
    (n : ℕ) (hn : n ≤ 8) :
    (guarded g0 baseDen v k n : ℝ) = 61*baseDen*scale n*den v*alt first5 k n :=
  guard_general first5 g0 baseDen h.start k hk n (start_alt k) hn

end
end HeapBounds.Truncation.Concrete.Count.Serial
