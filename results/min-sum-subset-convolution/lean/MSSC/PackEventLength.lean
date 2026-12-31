import MSSC.PackEventList
import MSSC.PackRoundPopulation

/-! A stationary change may come from a nonzero address, so the
number of moving occurrences is bounded by a possibly larger list. -/
namespace MSSC.Edition2.Dense.Trial
open Block FloorFilter FloorFilter.Packed Pack

variable {m d r : Nat} {p : Sheet m d r} (v : Pattern p) (t : Trial)

theorem events_length : ((t.events v).length:Int) =
    total v.cellCount fun c => total (2^v.t) fun a => total v.cutCount fun _ =>
      if v.active c a ∧ v.maskMotion c a.val ≠ 0 then 1 else 0 := by
  have e := events_sum v t (fun _ => 1)
  rwa [Rounds.sum_const,Int.mul_one] at e

theorem events_length_le : ((t.events v).length:Int) ≤
    total v.cellCount fun c => total (2^v.t) fun a => total v.cutCount fun _ =>
      if v.active c a ∧ a.val ≠ 0 then 1 else 0 := by
  rw [events_length]
  refine Rounds.accum_le fun c _ => Rounds.accum_le fun a _ => Rounds.accum_le fun u _ => ?_
  by_cases h : v.active c a ∧ v.maskMotion c a.val ≠ 0
  · rw [ite_eq_left h,ite_eq_left (And.intro h.1 (nonzero_address v c a h.2))]
    exact Int.le_refl _
  · rw [ite_eq_right h]
    split <;> decide

end MSSC.Edition2.Dense.Trial
