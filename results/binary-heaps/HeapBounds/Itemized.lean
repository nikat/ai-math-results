import HeapBounds.Sparse
import HeapBounds.Witness

/-! Word-indexed lower charges. Every charge is matched exactly once. -/
namespace HeapBounds.TermCheck
open Truncation Routing Sparse
noncomputable section

def bracket (v : ℤ) (a : ℝ) : Prop :=
  (v:ℝ) ≤ 10^32 * a ∧ 10^32 * a ≤ (v:ℝ) + 1

def Matches (integers : List ℤ) (amounts : List ℝ) : Prop :=
  ∃ order, amounts.Perm order ∧ List.Forall₂ bracket integers order

theorem Matches.supports {l : List ℤ} {t : List ℝ} (h : Matches l t) :
    Supports l t.sum := by
  obtain ⟨u,perm,h⟩ := h
  rw [perm.sum_eq]
  clear perm
  induction h with
  | nil => exact .nil
  | cons he _ ih =>
    rw [List.sum_cons]
    exact .cons he.1 he.2 ih

def baseAtoms (p : Visits 5 1 51) : List ℝ :=
  fixed 50 :: b63 / 64 ::
  (sparseRun 5 14).map (fun e => ((e.2:ℝ) / 2^112 * p.total e.1) / 64)

theorem baseAtoms_sum (p : Visits 5 1 51) (t : Tally 5 14 massR) :
    (baseAtoms p).sum = (baseData p t).center := by
  change _ = fixed 50 + b63 / 64 + t.grid.retain (fun i => p.total (t.rows.get i).1) / 64
  rw [grid_retain t p.total,baseAtoms,List.sum_cons,List.sum_cons]
  have aux (u : List (Word × ℕ)) :
      (u.map (fun e => ((e.2:ℝ) / 2^112 * p.total e.1) / 64)).sum =
      (u.map (fun e => (e.2:ℝ) / 2^112 * p.total e.1)).sum / 64 := by
    induction u with
    | nil => simp
    | cons e l ih => rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih,add_div]
  rw [aux,add_assoc]

def changeAtoms (p : Switch 5 1) (e : Word × ℕ) : List ℝ :=
  if e.1 = [] then [] else
    let a := scale5 * ((e.2:ℝ)/2^112)
    [a,a * p.after.total e.1,-(a * p.before.total e.1)]

def fiveAtoms (p : Switch 5 1) : List ℝ :=
  (sparseRun 5 13).flatMap (changeAtoms p)

theorem changeAtoms_sum (p : Switch 5 1)
    (same : p.after.total [] = p.before.total []) (e : Word × ℕ) :
    (changeAtoms p e).sum = scale5 * ((e.2:ℝ)/2^112 * p.diff e.1) := by
  by_cases h : e.1 = []
  · simp [changeAtoms,h,Switch.diff,Switch.test,same]
  · simp [changeAtoms,h,Switch.diff,Switch.test]
    ring

theorem fiveAtoms_sum (p : Switch 5 1) (t : Tally 5 13 mass5)
    (same : p.after.total [] = p.before.total []) :
    (fiveAtoms p).sum = retained p scale5 t noOmission := by
  have aux (u : List (Word × ℕ)) :
      (u.flatMap (changeAtoms p)).sum =
      scale5 * (u.map (fun e => (e.2:ℝ)/2^112 * p.diff e.1)).sum := by
    induction u with
    | nil => simp
    | cons e l ih =>
      rw [List.flatMap_cons,List.sum_append,changeAtoms_sum p same,ih,
        List.map_cons,List.sum_cons,mul_add]
  have hz : noOmission.value = 0 := by simp [Omitted.value,noOmission]
  rw [retained,hz,sub_zero]
  change _ = scale5 * t.grid.retain (fun i => p.diff (t.rows.get i).1)
  rw [grid_retain t p.diff,fiveAtoms,aux]

theorem ordinary {p : Kernels} (t : Tables) (h : Matches cellsBase (baseAtoms p.ordinary)) :
    Supports cellsBase (baseData p.ordinary t.base).center := by
  rw [← baseAtoms_sum]
  exact h.supports

theorem firstFive {p : Kernels} (t : Tables)
    (same : p.firstFive.after.total [] = p.firstFive.before.total [])
    (h : Matches cellsAdaptive (fiveAtoms p.firstFive)) :
    Supports cellsAdaptive (retained p.firstFive scale5 t.at5 noOmission) := by
  rw [← fiveAtoms_sum _ _ same]
  exact h.supports

end
end HeapBounds.TermCheck

#print axioms HeapBounds.TermCheck.ordinary
#print axioms HeapBounds.TermCheck.firstFive
