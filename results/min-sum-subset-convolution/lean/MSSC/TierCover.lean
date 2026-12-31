import MSSC.TierOrder
import MSSC.TaskPlan

/-! One quota plan per split occurrence, keeping the full
multiplicity of the cover even when orders coincide. -/
namespace MSSC.Covering.Tier
open Mixed Quota Join

variable {n : Nat} {p : List Nat} {is : List (Fin n)} {B : Shape}
  {c : Cut n} {q w : List Tint} {v : Index n}

def allPlans (n : Nat) (policy : Policy)
    (D : List Tint → List Nat → MapSpec n) (sel : List Tint → List Nat → Selection n) :=
  (histograms n).attach.flatMap fun t =>
    sortedPlans (designOf policy t.val) (histogram_size t.property) (D t.val) (sel t.val)

private theorem via_attach {α γ : Type} (l : List α) (f : α → List (List γ)) :
    (l.attach.flatMap fun x => (f x.val).flatten).Perm (l.flatMap f).flatten := by
  rw [List.flatMap_def,List.attach_map_val (f:=fun i => (f i).flatten)]
  induction l with
  | nil => exact .refl _
  | cons t ts ih =>
    rw [List.map_cons,List.flatten_cons,List.flatMap_cons,List.flatten_append]
    exact (List.Perm.refl _).append ih

theorem all_perm (policy : Policy)
    (D : List Tint → List Nat → MapSpec n) (sel : List Tint → List Nat → Selection n) :
    ((allPlans n policy D sel).flatMap Plan.cuts).Perm (taskCover n policy).groups.flatten := by
  rw [allPlans,List.flatMap_assoc]
  have h := flatMap_perm (l:=(histograms n).attach)
    (u:=fun t => (sortedPlans (designOf policy t.val) (histogram_size t.property)
      (D t.val) (sel t.val)).flatMap Plan.cuts)
    (v:=fun t => (orderedCells n t.val (designOf policy t.val)).flatten)
    (fun t _ => sorted_perm _ _ _ _)
  apply h.trans
  exact via_attach (histograms n) (fun t => orderedCells n t (designOf policy t))

end MSSC.Covering.Tier
