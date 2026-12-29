import HeapBounds.AdaptiveMatched
import HeapBounds.AdaptiveWinner
import HeapBounds.AdaptiveLoser

namespace HeapBounds.Truncation.Concrete.Count.Adaptive
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

open Stake (Slot V)

theorem certify {s : Family} {v : V} (h : confirms s v = true) (q : Slot)
    (a d : ℕ) (p : 0 < d) (e : v.read q * d = scale s * a) :
    measure s (fee q) = (a:ℝ)/d := by
  have hs : (scale s:ℝ) ≠ 0 := by
    cases s <;> norm_num [scale,Stake.seed]
  apply mul_left_cancel₀ hs
  rw [← checked h,mul_div_assoc',eq_div_iff (by exact_mod_cast p.ne')]
  unfold V.val
  exact_mod_cast e

theorem L_0 : L one = 1/1 := by
  exact certify picked_ok .mass 1 1 (by decide) (by decide +kernel)

theorem L_1 : L (run 0) = 0/1 := by
  exact certify picked_ok (.rate false false) 0 1 (by decide) (by decide +kernel)

theorem L_2 : L (run 1) = 7/1 := by
  exact certify picked_ok (.rate false true) 7 1 (by decide) (by decide +kernel)

theorem L_3 : L (run 2) = 12/1 := by
  exact certify picked_ok (.rate true false) 12 1 (by decide) (by decide +kernel)

theorem R_0 : R one = 1377500/34836250 := by
  exact certify opened_ok .mass 1377500 34836250 (by decide) (by decide +kernel)

theorem R_1 : R (run 0) = 65221/34836250 := by
  exact certify opened_ok (.rate false false) 65221 34836250 (by decide) (by decide +kernel)

theorem R_2 : R (run 1) = 7180221/34836250 := by
  exact certify opened_ok (.rate false true) 7180221 34836250 (by decide) (by decide +kernel)

theorem R_3 : R (run 2) = 14295221/34836250 := by
  exact certify opened_ok (.rate true false) 14295221 34836250 (by decide) (by decide +kernel)

theorem X_0 : X one = 3106998/4820500 := by
  exact certify winnerV_ok .mass 3106998 4820500 (by decide) (by decide +kernel)

theorem X_1 : X (run 0) = 2561778/4820500 := by
  exact certify winnerV_ok (.rate false false) 2561778 4820500 (by decide) (by decide +kernel)

theorem X_2 : X (run 1) = 23509773/4820500 := by
  exact certify winnerV_ok (.rate false true) 23509773 4820500 (by decide) (by decide +kernel)

theorem X_3 : X (run 2) = 39044763/4820500 := by
  exact certify winnerV_ok (.rate true false) 39044763 4820500 (by decide) (by decide +kernel)

theorem Y_0 : Y one = 2049375/186794375 := by
  exact certify loserV_ok .mass 2049375 186794375 (by decide) (by decide +kernel)

theorem Y_1 : Y (run 0) = 1464277/186794375 := by
  exact certify loserV_ok (.rate false false) 1464277 186794375 (by decide) (by decide +kernel)

theorem Y_2 : Y (run 1) = 11711152/186794375 := by
  exact certify loserV_ok (.rate false true) 11711152 186794375 (by decide) (by decide +kernel)

theorem Y_3 : Y (run 2) = 21958027/186794375 := by
  exact certify loserV_ok (.rate true false) 21958027 186794375 (by decide) (by decide +kernel)

end
end HeapBounds.Truncation.Concrete.Count.Adaptive
