import HeapBounds.PrefixAtom
import HeapBounds.GridProof

/-! # Compiling collected coefficients into a plan

The plan uses one balanced two-point row per coefficient. Signs
are retained in the full value. Absolute values occur only in
the variation estimate. -/
namespace HeapBounds.TermCheck.PrefixData
open Guard Guard.Prefix Truncation Routing Sparse Fast Payload
noncomputable section

structure Item where
  basis : Basis
  scale : ℝ
  fee : Fee

def Item.rows (i : Item) := i.basis.rows i.scale i.fee
def Item.full (i : Item) := i.scale * i.basis.value i.fee.price
def Item.limit (i : Item) := |i.scale| * i.basis.cost

def program (t : List Item) := t.flatMap Item.rows
def full (t : List Item) := (t.map Item.full).sum
def limit (t : List Item) := (t.map Item.limit).sum

theorem program_full (t : List Item) :
    ∑ j : Fin (program t).length, ((program t).get j).full = full t := by
  rw [Routing.sum_indexed _ Guard.Prefix.Row.full]
  unfold full program
  induction t with
  | nil => simp
  | cons e t ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons,
      Item.rows,Basis.full]
    rfl

theorem program_bound (t : List Item) :
    ∑ j : Fin (program t).length, ((program t).get j).loss ≤ limit t := by
  rw [Routing.sum_indexed _ Guard.Prefix.Row.loss]
  unfold limit program
  induction t with
  | nil => simp
  | cons e t ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    exact add_le_add (e.basis.loss _ _) ih

variable {k s : ℕ} {p : Switch k s} {scale cap : ℝ}

/-- The uncut prediction is a finite price on the actual checked
word table. No clipping or rounding appears in this equation. -/
def Expansion (p : Switch k s) (scale : ℝ) (grid : Fast.Tree)
    (roots : List ℝ) (items : List Item) : Prop :=
  scale * ((report grid 13).map fun e => ((e.2:ℝ)/2^112) * p.diff e.1).sum =
    roots.sum + full items

def compile {grid : Fast.Tree} {roots : List ℝ} {items : List Item}
    (h : Expansion p scale grid roots items)
    (concrete : (sparseRun k 13).Perm (report grid 13))
    (budget : limit items ≤ cap / 10^28) : Plan p scale cap where
  roots := roots
  size := (program items).length
  rows := (program items).get
  expand := by
    rw [(concrete.map fun e => ((e.2:ℝ)/2^112)*p.diff e.1).sum_eq,program_full]
    exact h
  budget := (program_bound items).trans budget

end
end HeapBounds.TermCheck.PrefixData

#print axioms HeapBounds.TermCheck.PrefixData.compile
