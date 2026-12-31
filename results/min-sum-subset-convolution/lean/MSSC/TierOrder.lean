import MSSC.TierRestore
import MSSC.TierRecolor

/-! Relate complete ordered splits to the paired cells used in
the sorted cover. Restoring a placement commutes with recoloring. -/
namespace MSSC.Covering.Tier
open Mixed Quota Join

variable {n : Nat} {p : List Nat} {is : List (Fin n)} {B : Shape}
  {c : Cut n} {q w : List Tint} {v : Index n}

theorem split_order (r : Roles) (hp : (List.range n).Perm p) (len : B.flatten.length = n) :
    (splitCuts n (recolor r B) p).Perm
      (((pairedCells B).map fun c => c.map (restore n r p)).flatten) := by
  rw [splitCuts,←List.map_flatten]
  apply List.Perm.trans ((placement_perm r B).map _)
  rw [List.map_map]
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro y hy
  exact (restore_map r hp ((pairedCells_mem.mp hy).flatten_perm.length_eq.trans len)).symm

variable (L : Layout (orderedType q)) (len : q.length = n)
  (D : List Nat → MapSpec n) (sel : List Nat → Selection n)

include len in
theorem shape_length : L.shape.flatten.length = n := by
  rw [←L.profile.length_eq,orderedType,List.length_map,len]

def sortedPlans : List (Plan n) :=
  let size := shape_length L len
  L.family.orders.attach.map fun u =>
    Plan.ofSelection (sortRoles q) (recolor (sortRoles q) L.shape) u.val
      (by rw [←size]; exact L.family.valid _ u.property)
      ((recolor_len _ _).trans size) (D u.val) (sel u.val)

theorem sorted_cuts :
    (sortedPlans L len D sel).flatMap Plan.cuts =
      L.family.orders.flatMap (splitCuts n (recolor (sortRoles q) L.shape)) := by
  rw [sortedPlans,List.flatMap_map]
  change (L.family.orders.attach.map (fun u =>
    splitCuts n (recolor (sortRoles q) L.shape) u.val)).flatten = _
  rw [List.attach_map_val]; rfl

private theorem flat_flatMap {α γ : Type} (l : List α) (f : α → List (List γ)) :
    (l.flatMap f).flatten = l.flatMap (fun a => (f a).flatten) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,List.flatten_append,ih,List.flatMap_cons]

theorem sorted_perm :
    ((sortedPlans L len D sel).flatMap Plan.cuts).Perm (orderedCells n q L).flatten := by
  rw [sorted_cuts,orderedCells,flat_flatMap]
  apply flatMap_perm
  intro u hu
  exact split_order _ (by rw [←shape_length L len]; exact L.family.valid u hu) (shape_length L len)

end MSSC.Covering.Tier
