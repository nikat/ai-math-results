import HeapBounds.Itemized
import HeapBounds.Mass
import HeapBounds.Prefix

/-!
# From signed prefix data to the interval

The upper six changes may involve different sets of signed rows. For each
retained prefix we expose the two endpoint charges separately. A negative
row multiplier is allowed. The cutoff precedes multiplication by that
multiplier. All zero charges are deleted before rounding.
-/
namespace HeapBounds.TermCheck
open Truncation Routing Sparse Guard.Prefix
open scoped Classical
noncomputable section

def removeZeros (l : List ℝ) := l.filter (fun x => decide (x ≠ 0))

theorem removeZeros_sum (l : List ℝ) : (removeZeros l).sum = l.sum := by
  induction l with
  | nil => simp [removeZeros]
  | cons a l ih => by_cases h : a = 0 <;> simp [removeZeros,h] at ih ⊢ <;> exact ih

theorem sum_expand {α : Type} (l : List α) (f : α → List ℝ) (g : α → ℝ)
    (h : ∀ i, (f i).sum = g i) : (l.flatMap f).sum = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons,List.sum_append,h,ih,List.map_cons,List.sum_cons]

def edges (r : Guard.Prefix.Row) (w : Guard.Word) :=
  let a := r.factor * coeff r.law w
  [a * r.pay w, -(a * r.pay w.dropLast)]

def atoms (r : Guard.Prefix.Row) := (kept r.law).toList.flatMap (edges r)

theorem atoms_sum (r : Guard.Prefix.Row) : (atoms r).sum = r.retain := by
  rw [atoms,sum_expand _ _ (fun v => r.factor * (coeff r.law v * delta r.pay v)) _,
    Finset.sum_map_toList,Guard.Prefix.Row.retain,clipped,Finset.mul_sum]
  intro w
  simp only [edges,List.sum_cons,List.sum_nil,delta]
  ring

/-- A reduction of a full price to root charges and finite signed child
laws. The equation precedes clipping and has no numerical price target. -/
structure Plan {k s : ℕ} (p : Switch k s) (scale cap : ℝ) where
  roots : List ℝ
  size : ℕ
  rows : Fin size → Guard.Prefix.Row
  expand : scale * ((sparseRun k 13).map (fun e => (e.2:ℝ)/2^112 * p.diff e.1)).sum =
    roots.sum + ∑ i, (rows i).full
  budget : ∑ i, (rows i).loss ≤ cap / 10^28

namespace Plan
variable {k s : ℕ} {p : Switch k s} {a cap d : ℝ} (r : Plan p a cap)

def omission : Omitted cap := omitted r.rows r.budget

def entries := removeZeros
  (r.roots ++ (Finset.univ : Finset (Fin r.size)).toList.flatMap (fun i => atoms (r.rows i)))

theorem total (t : Tally k 13 d) :
    r.entries.sum = retained p a t r.omission := by
  rw [entries,removeZeros_sum,List.sum_append,
    sum_expand _ _ _ (fun i => atoms_sum (r.rows i)),Finset.sum_map_toList]
  change _ = a * t.grid.retain (fun i => p.diff (t.rows.get i).1) - r.omission.value
  rw [grid_retain t p.diff,r.expand,omission,Guard.Prefix.center]

end Plan

end
end HeapBounds.TermCheck
#print axioms HeapBounds.TermCheck.Plan.total
