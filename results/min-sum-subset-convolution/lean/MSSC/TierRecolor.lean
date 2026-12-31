import MSSC.TierBuild
import MSSC.SortedCover

/-! Layouts in the task cover use sorted colours. Relabel each slice
before invoking the independent quota generators. -/
namespace MSSC.Covering.Tier
open Mixed Quota Join

variable {n : Nat} {p : List Nat} {is : List (Fin n)} {B : Shape}
  {c : Cut n} {q w : List Tint} {v : Index n}

private theorem nodup_sub {α : Type} [DecidableEq α] {xs ys : List α}
    (nd : xs.Nodup) (sub : xs ⊆ ys) (len : xs.length = ys.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    have : ys = [] := List.eq_nil_of_length_eq_zero len.symm
    subst ys; exact .refl _
  | cons x xs ih =>
    have mem := sub List.mem_cons_self
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    apply List.cons_perm_iff_perm_erase.mpr
    refine ⟨mem,ih tail ?_ ?_⟩
    · intro y hy
      have ne : y ≠ x := fun e => absent (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hy))
    · rw [List.length_erase_of_mem mem,←len,List.length_cons]; omega

def recolor (r : Roles) (B : Shape) := B.map (List.map r.inv)

theorem recolor_len (r : Roles) (B : Shape) :
    (recolor r B).flatten.length = B.flatten.length := by
  rw [recolor,←List.map_flatten,List.length_map]

theorem recolor_count (r : Roles) (B : Shape) :
    partCount (recolor r B) = partCount B := by
  induction B with
  | nil => rfl
  | cons q B ih =>
    rw [recolor,List.map_cons,partCount,←recolor,ih,partCount]
    exact congrArg (· * partCount B) (r.reverse.classCount q)

theorem arranged_map (f : Tint → Tint) (h : Arranged B w) :
    Arranged (B.map (List.map f)) (w.map f) := by
  induction B generalizing w with
  | nil => simp [Arranged,show w = [] from h]
  | cons q B ih =>
    obtain ⟨u,v,rfl,hu,hv⟩ := h
    exact ⟨_,_,List.map_append,hu.map f,ih hv⟩

theorem placement_perm (r : Roles) (B : Shape) :
    (placementWords (recolor r B)).Perm ((pairedCells B).flatten.map (List.map r.inv)) := by
  apply nodup_sub (placementWords_nodup _)
  · intro y hy
    have h := arranged_map r.tof (mem_placementWords.mp hy)
    rw [recolor,List.map_map,show (List.map r.tof ∘ List.map r.inv) = id from
      funext (fun a => r.map_right a),List.map_id] at h
    exact List.mem_map.mpr ⟨_,pairedCells_mem.mpr h,r.map_left y⟩
  · rw [placementWords_length,recolor_count,List.length_map,List.length_flatten,
      List.map_congr_left (g:=fun _ => numCuts B) (fun _ h => pairedCells_width B _ h),
      List.map_const',List.sum_replicate_nat,pairedCells_length,paired_factor]

end MSSC.Covering.Tier
