import MSSC.PackEventLength
import MSSC.PackEventOffsets

/-! The same counters used for explicit corrections also count trials
of partial tags. At full precision an occurrence is charged at most once. -/
namespace MSSC.Edition2.Dense.Trial
open Block FloorFilter FloorFilter.Packed Pack

variable {m d r : Nat} {p : Sheet m d r} (v : Pattern p) (t : Trial)

private theorem total_zero (k : Nat) : (total k fun _ => 0) = 0 := by
  rw [total,Rounds.sum_const,Int.mul_zero]

theorem events_score (format : p.Format) (sound : v.Sound) (b : Nat)
    (g : Tags.Table) (q w : Nat) :
    (Tags.score (Tags.cohort (t.events v) b) (offsets t.cs) g q w : Int) =
      total v.cellCount fun c => total (2^v.t) fun a => total v.cutCount fun u =>
        total (4^t.cs.length) fun i =>
          if v.active c a ∧ v.maskMotion c a.val ≠ 0 ∧ (v.maskMotion c a.val).log2 = b ∧
            ExactFilter.hit q
              ((t.event v c a u).atWidth v.n (Tags.put g b w) - ↑(offset t.cs i.val))
          then 1 else 0 := by
  rw [score_sum,events_sum]
  refine total_congr fun c => total_congr fun a => total_congr fun u => ?_
  by_cases h : v.active c a ∧ v.maskMotion c a.val ≠ 0 ∧ (v.maskMotion c a.val).log2 = b
  · have pivot := event_pivot v t c a u format sound h.1 h.2.1
    rw [← h.2.2]
    simp only [ne_eq,not_false_eq_true,h.1,h.2.1,Tags.Record.event,true_and,ite_true]
    refine total_congr fun i => ?_
    rw [Tags.Record.candidate _ g pivot]
    rfl
  · have no (i : Fin (4^t.cs.length)) : ¬ (v.active c a ∧ v.maskMotion c a.val ≠ 0 ∧
        (v.maskMotion c a.val).log2 = b ∧ ExactFilter.hit q
        ((t.event v c a u).atWidth v.n (Tags.put g b w) - ↑(offset t.cs i.val))) :=
      fun H => h ⟨H.1,H.2.1,H.2.2.1⟩
    simp only [no,ite_false,total_zero]
    split
    next h' => exact ite_eq_right (fun hb => h ⟨h'.1,h'.2,hb⟩)
    next => rfl

theorem events_hit (format : p.Format) (sound : v.Sound) (g : Tags.Table) :
    ((t.events v).countP (Tags.hit t.cs g) : Int) =
      total v.cellCount fun c => total (2^v.t) fun a => total v.cutCount fun u =>
        total (4^t.cs.length) fun i =>
          if v.active c a ∧ v.maskMotion c a.val ≠ 0 ∧
              ExactFilter.hit (volume t.cs)
                ((t.event v c a u).atWidth v.n g - ↑(offset t.cs i.val))
          then 1 else 0 := by
  rw [hit_sum,events_sum]
  refine total_congr fun c => total_congr fun a => total_congr fun u => ?_
  by_cases h : v.active c a ∧ v.maskMotion c a.val ≠ 0
  · simp only [ne_eq,not_false_eq_true,h.1,h.2,true_and,ite_true,Tags.Record.moving _ g
      (event_pivot v t c a u format sound h.1 h.2)]
  · simp only [← and_assoc,h,false_and,ite_false,total_zero]

end MSSC.Edition2.Dense.Trial
