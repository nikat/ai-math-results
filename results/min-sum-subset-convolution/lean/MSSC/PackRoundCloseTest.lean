import MSSC.PackRoundStage

/-! The test for closing a live cell is the sum of its accepted gaps,
multiplied by a positive integer. No exact division or uniqueness of
a passing cut is needed. -/
namespace MSSC.Edition2.Rounds
open MSSC.FloorFilter.Packed MSSC.Pack

variable {C K : Nat}

theorem sum_nonneg {α : Type} {xs : List α} {f : α → Int}
    (h : ∀ x, 0 ≤ f x) : 0 ≤ accum xs f := by
  rw [← accum_zero xs]
  exact accum_le fun i _ => h i

theorem sum_zero_iff {α : Type} {xs : List α} {f : α → Int} (h : ∀ x, 0 ≤ f x) :
    accum xs f = 0 ↔ ∀ x ∈ xs, f x = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [accum_cons,List.forall_mem_cons,← ih]
    have a := h x
    have b := sum_nonneg (xs:=xs) h
    omega

theorem cut_sum_zero {f : Fin K → Int} (h : ∀ u, 0 ≤ f u) :
    accum (List.finRange K) f = 0 ↔ ∀ u, f u = 0 := by
  simp only [sum_zero_iff h,List.mem_finRange,forall_const]

private theorem sum_sub {α : Type} (xs : List α) (f g : α → Int) :
    accum xs (fun i => f i - g i) = accum xs f - accum xs g := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [accum_cons,ih,accum_cons,accum_cons]; omega

variable (g : DataSet C K) (cs : List Lane) (κ : Fin C → Nat)

def weightedSum (c : Fin C) (f : Fin K → Int) : Int :=
  (κ c : Int) * accum (List.finRange K) (fun u => if pass g cs c u then f u else 0)

def sumX (c : Fin C) := weightedSum g cs κ c fun u => (g c u).1
def sumY (c : Fin C) := weightedSum g cs κ c fun u => (g c u).2.1

theorem weighted_terms (c : Fin C) (f : Fin K → Int) :
    weightedSum g cs κ c f = accum (List.finRange K)
      (fun u => if pass g cs c u then (κ c : Int) * f u else 0) := by
  rw [weightedSum,← mul_accum]
  apply accum_congr
  intro i _
  split <;> simp

theorem weighted_one (c : Fin C) : weightedSum g cs κ c (fun _ => 1) = corrected g cs κ c := rfl

theorem weighted_gap (c : Fin C) (z : Int) (hz : ∀ u, (g c u).2.2 = z) :
    sumX g cs κ c + sumY g cs κ c - z * corrected g cs κ c =
      weightedSum g cs κ c (gap g c) := by
  unfold sumX sumY weightedSum corrected count
  rw [← Int.mul_add,Int.mul_left_comm z,← Int.mul_sub,← accum_add,← mul_accum,← sum_sub]
  apply congrArg (Int.mul (κ c : Int))
  apply accum_congr
  intro u _
  by_cases hit : pass g cs c u <;> simp [hit,gap,hz u]

theorem false_nonneg (c : Fin C) : 0 ≤ falseCount g cs c := by
  apply sum_nonneg
  intro u
  split <;> omega

theorem false_zero_iff (c : Fin C) :
    falseCount g cs c = 0 ↔ ∀ u, pass g cs c u → gap g c u = 0 := by
  rw [falseCount,cut_sum_zero (by intro u; split <;> omega)]
  apply forall_congr'
  intro u
  by_cases hit : pass g cs c u <;> by_cases z : gap g c u = 0 <;> simp [hit,z,falseHit]

variable (live : Fin C → Bool) (N X Y Z : Fin C → Int)

def closed (c : Fin C) := live c && decide (X c + Y c - Z c * N c = 0)
def nextLive (c : Fin C) := live c && decide (X c + Y c - Z c * N c ≠ 0)

/-- All sum and value specifications are restricted to the current
live cells. Entries for previously closed cells may be overwritten. -/
structure Closes (g : DataSet C K) (cs : List Lane) (live : Fin C → Bool)
    (κ : Fin C → Nat) (N X Y Z : Fin C → Int) : Prop where
  nonneg : ∀ c u, 0 ≤ gap g c u
  positive : ∀ c, 0 < κ c
  number : ∀ c, live c = true → N c = corrected g cs κ c
  first : ∀ c, live c = true → X c = sumX g cs κ c
  second : ∀ c, live c = true → Y c = sumY g cs κ c
  target : ∀ c, live c = true → ∀ u, (g c u).2.2 = Z c

namespace Closes
variable {g : DataSet C K} {cs : List Lane} {live : Fin C → Bool}
    {κ : Fin C → Nat} {N X Y Z : Fin C → Int} {c : Fin C}
    (h : Closes g cs live κ N X Y Z)
include h

theorem criterion (on : live c = true) :
    X c + Y c - Z c * N c = 0 ↔ ∀ u, pass g cs c u → gap g c u = 0 := by
  have pos : (κ c : Int) ≠ 0 := Int.ne_of_gt (Int.natCast_pos.mpr (h.positive c))
  rw [h.number c on,h.first c on,h.second c on,weighted_gap _ _ _ c _ (h.target c on),
    weightedSum,Int.mul_eq_zero,or_iff_right pos,cut_sum_zero]
  · apply forall_congr'
    intro u
    by_cases hit : pass g cs c u <;> simp [hit]
  · intro u
    split
    · exact h.nonneg c u
    · exact Int.le_refl _

theorem pass_iff (good : Good cs) (cl : closed live N X Y Z c = true) (u : Fin K) :
    pass g cs c u ↔ gap g c u = 0 := by
  obtain ⟨on,z⟩ := Bool.and_eq_true_iff.mp cl
  exact ⟨(h.criterion on).mp (of_decide_eq_true z) u,passes_exact g cs good⟩

theorem closed_iff :
    closed live N X Y Z c = true ↔ live c = true ∧ falseCount g cs c = 0 := by
  rw [closed,Bool.and_eq_true_iff,decide_eq_true_eq,false_zero_iff]
  by_cases on : live c = true
  · rw [h.criterion on]
  · simp [on]

theorem open_iff :
    nextLive live N X Y Z c = true ↔ live c = true ∧ 1 ≤ falseCount g cs c := by
  rw [nextLive,Bool.and_eq_true_iff,decide_eq_true_eq]
  by_cases on : live c = true
  · have e := (h.criterion on).trans (false_zero_iff g cs c).symm
    have := false_nonneg g cs c
    rw [ne_eq,e]
    simp only [on,true_and]
    omega
  · simp [on]

end Closes
end MSSC.Edition2.Rounds
