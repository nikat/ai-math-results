import MSSC.LetterRightPlan

/-! Use the right-letter plan directly or choose the shorter of the two
explicit one-copy decompositions. The engine budget also covers all
three alphabet lengths. No search or asymptotic rank input is needed. -/
namespace MSSC.RAM.Flow.LetterK.Spec
open Covering Kron MosaicK

variable {s r : Nat} (L : Spec s r)

local notation "X₀" => L.R*2^L.t*Quota.ways s L.x
local notation "Y₀" => Quota.ways s L.y
local notation "Z₀" => L.R*(r*(Quota.ways L.h L.q * 2^(L.h-L.q)))
local notation "A₀" => L.R*2^L.t*L.xs.length
local notation "B₀" => L.ys.length
local notation "C₀" => L.R*L.zs.length

def rightBudget := max (max (X₀) (Y₀)) (max (Z₀) L.rightCount)

def oneCopyPlan : Plan (A₀) (B₀) (C₀) 1 :=
  if L.rightCount ≤ (X₀)*(Y₀) then L.rightPlan else trivialPlan L.T.tensor

def oneCopyBudget := min L.productBudget L.rightBudget

theorem oneCopyPlan_correct : Tensor.Represents L.T.tensor L.oneCopyPlan := by
  unfold oneCopyPlan
  split
  · exact L.rightPlan_correct
  · exact trivialPlan_correct _

theorem oneCopyPlan_length : L.oneCopyPlan.length = min ((X₀)*(Y₀)) L.rightCount := by
  unfold oneCopyPlan
  split
  · rw [L.rightPlan_length,Nat.min_eq_right (by assumption)]
  · rw [trivialPlan_length,L.dimensions.1,L.dimensions.2.1,Nat.min_eq_left (by omega)]

theorem oneCopyBudget_eq :
    L.oneCopyBudget = max (max (X₀) (Y₀)) (max (Z₀) (min ((X₀)*(Y₀)) L.rightCount)) := by
  have px : 0 < X₀ := by
    rw [←L.dimensions.1]
    exact Nat.mul_pos (Nat.mul_pos L.rows (Nat.two_pow_pos _)) L.xs_pos
  have py : 0 < Y₀ := L.dimensions.2.1 ▸ L.ys_pos
  have xb := Nat.le_mul_of_pos_right (X₀) py
  have yb := Nat.le_mul_of_pos_left (Y₀) px
  unfold oneCopyBudget productBudget rightBudget
  omega

variable (room : L.need + L.q ≤ L.h) (tail : Nat) (bound : tail ≤ s-L.h)
  (x : L.x = L.need + (s-L.h-tail)) (y : L.y = L.q+tail)
  (zero : ∀ i k, L.action (Mask.zeroAddr L.t) i k = false)
  (w digit : Nat) (pos : 0 < digit)

include room bound x y zero pos

theorem engine_right :
    ∃ E : Engine (L.R*2^L.t) L.xs.length (B₀) (C₀) s r 1 L.rightBudget w digit,
      E.T = L.T ∧ E.plan = L.rightPlan := by
  refine L.engine_of_plan room tail bound x y zero w digit pos ?_ ?_ ?_
    Nat.zero_lt_one _ L.rightPlan_correct ?_
  · exact Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)
  · exact Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)
  · exact Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  · rw [L.rightPlan_length,Nat.pow_one]
    exact Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)

theorem engine_oneCopy :
    ∃ E : Engine (L.R*2^L.t) L.xs.length (B₀) (C₀) s r 1 L.oneCopyBudget w digit,
      E.T = L.T ∧ E.plan = L.oneCopyPlan := by
  refine L.engine_of_plan room tail bound x y zero w digit pos ?_ ?_ ?_
    Nat.zero_lt_one _ L.oneCopyPlan_correct ?_
  all_goals rw [L.oneCopyBudget_eq]
  · exact Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)
  · exact Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)
  · exact Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  · rw [L.oneCopyPlan_length,Nat.pow_one]
    exact Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)

end MSSC.RAM.Flow.LetterK.Spec
