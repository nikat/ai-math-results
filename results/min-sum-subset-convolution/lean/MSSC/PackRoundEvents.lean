import MSSC.PackRoundCounts
import MSSC.FloorFilterScan

/-! Translate the false hits in live cells to a list of unit-weight
events. Equal triples may occur at different cuts of a single cell. -/
namespace MSSC.Edition2.Rounds
open MSSC.FloorFilter MSSC.FloorFilter.Packed MSSC.Pack

variable {C K : Nat} (g : DataSet C K) (cs : List Lane) (live : Fin C → Bool)

def event (v : Fin C × Fin K) := unit (g v.1 v.2)

def events (xs : List (Fin C × Fin K)) : List Select.Event :=
  (xs.filter (fun v => live v.1 && decide (falseHit g cs v.1 v.2))).map (event g)

def pairs (C K : Nat) := cross (List.finRange C) (List.finRange K)
def active := events g cs live (pairs C K)

theorem small (B : Nat) (bound : ∀ c u, (gap g c u).natAbs < 2^B) :
    ∀ x ∈ active g cs live, Select.Small B x := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  have f := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp hv).2).2
  exact ⟨f.2,bound _ _⟩

private theorem as_sum (qs : List (Fin C × Fin K)) :
    (↑(Select.total (events g cs live qs)) : Int) =
      accum qs (fun z => if live z.1 then if falseHit g cs z.1 z.2 then 1 else 0 else 0) := by
  induction qs with
  | nil => rfl
  | cons z qs ih =>
    by_cases b : live z.1 = true <;> by_cases v : falseHit g cs z.1 z.2 <;>
      simp only [events,List.filter_cons,b,v,decide_true,decide_false,Bool.and_true,
        Bool.and_false,ite_true,ite_false,Bool.false_eq_true,List.map_cons,
        accum_cons,Select.total,List.sum_cons,event,unit,Int.natCast_add] at ih ⊢ <;> omega

theorem accepted_more (l : Nat) (a : Select.Choice) (c : Fin C) (u : Fin K) :
    falseHit g ((l,a)::cs) c u ↔ falseHit g cs c u ∧
      Select.hit (radix l) a (event g (c,u)) = true := by
  simp [falseHit,pass,accept,Select.hit,event,unit,and_left_comm,and_comm]
  intro _ _
  exact ⟨fun z => decide_eq_true z, of_decide_eq_true⟩

theorem active_more (l : Nat) (a : Select.Choice) :
    active g ((l,a)::cs) live =
      (active g cs live).filter (Select.hit (radix l) a) := by
  unfold active events
  rw [List.filter_map,List.filter_filter]
  apply congrArg (List.map (event g))
  apply List.filter_congr
  intro z _
  simp [accepted_more,Bool.and_comm,Bool.and_left_comm]

theorem total_eq : (↑(Select.total (active g cs live)) : Int) =
    over live (falseCount g cs) := by
  unfold active pairs
  rw [as_sum,accum_product _ _ (fun i u => if live i then if falseHit g cs i u then (1:Int) else 0 else 0)]
  apply accum_congr
  intro c _
  by_cases h : live c = true <;> simp [h,falseCount]

theorem trial_eq (l : Nat) (a : Select.Choice) :
    (↑(Select.score (radix l) (active g cs live) a) : Int) =
      over live (falseCount g ((l,a)::cs)) := by
  rw [Select.score,← active_more,total_eq]

end MSSC.Edition2.Rounds
