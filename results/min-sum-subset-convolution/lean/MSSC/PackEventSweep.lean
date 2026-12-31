import MSSC.PackEventTotals
import MSSC.PackRefundScope

/-! At every precision a count of residue matches uses one
nonzero-address sweep. No list of events is built in memory. -/
namespace MSSC.Edition2.Dense.Trial
open Block FloorFilter FloorFilter.Packed Pack

variable {m d r : Nat} {p : Sheet m d r} (v : Pattern p) (t : Trial)

open Contraction

private theorem sweep_gate (c : v.Place) (a : v.Address) (N : Nat)
    (P : Fin N → Prop) [DecidablePred P] :
    (if v.active c a ∧ a.val ≠ 0 then
      total N (fun i => if v.maskMotion c a.val ≠ 0 ∧ P i then 1 else 0) else 0) =
      total N (fun i => if v.active c a ∧ v.maskMotion c a.val ≠ 0 ∧ P i then 1 else 0) := by
  by_cases h : v.active c a ∧ a.val ≠ 0
  · rw [ite_eq_left h]
    simp only [h.1,true_and]
  · rw [ite_eq_right h]
    have no (i : Fin N) : ¬ (v.active c a ∧ v.maskMotion c a.val ≠ 0 ∧ P i) :=
      fun H => h ⟨H.1,nonzero_address v c a H.2.1⟩
    simp only [no,ite_false,total,Rounds.sum_const,Int.mul_zero]

theorem sweep_bound : ((t.events v).length:Int) ≤ v.sweep (fun _ _ _ => 1) :=
  events_length_le v t

theorem sweep_hits (format : p.Format) (sound : v.Sound) :
    v.sweep (Rectangle.totalHits (v:=v) t true (bits t.cs) 0) =
      ((t.events v).countP (Tags.hit t.cs t.g):Int) := by
  rw [events_hit v t format sound,Pattern.sweep]
  refine total_congr fun c => total_congr fun a => total_congr fun u => ?_
  simp only [Rectangle.totalHits,Rectangle.test,Rectangle.selected,true_or,and_true,volume]
  exact sweep_gate v c a _ (fun i => ExactFilter.hit (2^bits t.cs)
    ((t.event v c a u).atWidth v.n t.g - ↑(offset t.cs i.val)))

def retag (g : Tags.Table) : Trial := { t with g := g }

theorem retag_event (g : Tags.Table) (c : v.Place) (a : v.Address) (u : v.Part) :
    (t.retag g).event v c a u = t.event v c a u := rfl

theorem retag_cs (g : Tags.Table) : (t.retag g).cs = t.cs := rfl
theorem retag_g (g : Tags.Table) : (t.retag g).g = g := rfl

theorem sweep_score (format : p.Format) (sound : v.Sound)
    (b : Nat) (g : Tags.Table) (e w : Nat) :
    v.sweep (Rectangle.paid (v:=v) (t.retag (Tags.put g b w))
      .cell .z false e b 0) =
    (Tags.score (Tags.cohort (t.events v) b) (offsets t.cs) g (2^e) w:Int) := by
  rw [events_score v t format sound,Pattern.sweep]
  refine total_congr fun c => total_congr fun a => total_congr fun u => ?_
  simp only [Rectangle.paid,Rectangle.test,Rectangle.selected,Bool.false_eq_true,false_or,
    retag_cs,retag_event,retag_g,and_assoc,Sort.Matching.contribution,ite_false,ite_true]
  exact sweep_gate v c a (4^t.cs.length) (fun i =>
    (v.maskMotion c a.val).log2 = b ∧ ExactFilter.hit (2^e)
      ((t.event v c a u).atWidth v.n (Tags.put g b w) - ↑(offset t.cs i.val)))

end MSSC.Edition2.Dense.Trial
