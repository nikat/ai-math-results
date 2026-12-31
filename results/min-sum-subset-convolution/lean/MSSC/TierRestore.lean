import MSSC.TierBuild
import MSSC.SortedCover

/-! Reversing the role permutation commutes with restoring the
coordinates of a full placement. -/
namespace MSSC.Covering.Tier

theorem restore_map {n : Nat} {p : List Nat} {y : List Tint} (r : Roles)
    (hp : (List.range n).Perm p) (len : y.length = n) :
    restore n r p y = decode (unorder n p (y.map r.inv)) := by
  apply congrArg decode
  funext i
  have mem : i.val ∈ p := hp.mem_iff.mp (List.mem_range.mpr i.isLt)
  have idx : p.idxOf i.val < y.length := by
    rw [len.trans (List.length_range.symm.trans hp.length_eq)]
    exact List.idxOf_lt_length_of_mem mem
  unfold unorder
  rw [List.getElem?_map,List.getElem?_eq_getElem idx]
  rfl

theorem flatMap_perm {α : Type _} {β : Type _} {l : List α} {u v : α → List β}
    (h : ∀ a ∈ l, (u a).Perm (v a)) : (l.flatMap u).Perm (l.flatMap v) := by
  induction l with
  | nil => exact .refl _
  | cons a l ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (h a List.mem_cons_self).append (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

end MSSC.Covering.Tier
