import MSSC.PackEventSweep

/-! The same address sweep, now emitting signed terms. At full
precision it subtracts precisely the moving part of the raw table. -/
namespace MSSC.Edition2.Dense.Trial
open Block FloorFilter FloorFilter.Packed Pack

variable {m d r : Nat} {p : Sheet m d r} (v : Pattern p) (t : Trial)

open Contraction

variable (o : Output) (l : Leg) (j : Nat) (c : v.Place) (a : v.Address) (u : v.Part)

theorem paid_moving (ne : v.maskMotion c a.val ≠ 0) :
    Rectangle.paid (v:=v) t o l true (bits t.cs) 0 j c a u =
      if t.passed v c a u then
        (if label v o l c a u = j then -t.weight v c a u else 0) else 0 := by
  simp only [Rectangle.paid,Rectangle.test,Rectangle.selected,ne_eq,ne,not_false_eq_true,
    true_or,true_and,Sort.Matching.contribution,ite_true]
  exact offsetSum t.cs ((t.event v c a u).atWidth v.n t.g)
    (if label v o l c a u = j then -t.weight v c a u else 0)

theorem sweep_correction :
    v.sweep (Rectangle.paid (v:=v) t o l true (bits t.cs) 0 j) =
      t.correction v o l j := by
  unfold Pattern.sweep correction
  refine total_congr fun c => total_congr fun a => total_congr fun u => ?_
  by_cases h : v.maskMotion c a.val = 0
  · simp only [refund,h,ite_true,Rectangle.paid,Rectangle.test,Rectangle.selected,ne_eq,
      not_true_eq_false,false_and,ite_false,total,Rounds.sum_const,Int.mul_zero,ite_self]
  · rw [paid_moving v t o l j c a u h,refund,ite_eq_right h,term]
    by_cases act : v.active c a
    · rw [ite_eq_left (And.intro act (nonzero_address v c a h))]
      by_cases pass : t.passed v c a u <;> by_cases dst : label v o l c a u = j <;>
        simp [act,pass,dst]
    · simp [act]

end MSSC.Edition2.Dense.Trial
