import HeapBounds.SortingWiring

/-! The chosen calendar as a concrete list of executable joins. -/
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Truncation.Concrete Truncation.Concrete.Boundary Upper Upper.Realization
open Inventory.Lower.Sorting Inventory.Lower.Sorting.Parents
open scoped Classical
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest

open HeldSites HeldSites.Calendar HeldSites.Calendar.Matching Inventory
open Inventory.Lower.Sorting.Parents.Tickets
local instance : Fintype State := alphabet
set_option linter.concreteInstances false

variable {k : ℕ}

structure Job63 where
  x : ℕ
  guard : Bool
  u : l.Group
  v : l.Group
  good : admissible guard u v

def pass63 : Upper.Task Job63 layer5.S Out63 where
  before i := insert i.x (pair (l.full i.u) (l.full i.v))
  after := labels5.full
  mark z := labels5.mark z.2
  code i := merge63 i.x i.guard i.u i.v
  law i := kernel63 i.guard i.u i.v
  fee i := price63 i.guard i.u i.v
  path i v := merge63_path v i.x i.u i.v i.guard
  ok i t c w f h := (merge63_ok t c i.x w f h i.guard i.u i.v i.good).change
    (kernel63_eq i.u i.v i.guard f)

variable [LinearOrder State] (s : Sample k)
def job63 (i : Index63 k) : Job63 where
  x := 2^k/64 - 1 + i.val
  guard := (link63 s i).1
  u := row s (source63 s i true)
  v := row s (source63 s i false)
  good := by
    intro h
    rw [row_mark,row_mark,source_eq,source_eq]
    exact physical.route_guard k s (link_eq s i) h

def jobs63 := List.ofFn (job63 s)
def marks63 := pass63.marks (jobs63 s) (value s)
def read63At (i : Fin (2^k)) := (marks63 s)[i.val]?

def session63 : Series.Trace63 where
  value _ i t := read63At t i
  choice _ _ _ := none
  tests _ _ _ := 0

theorem quote63 (i : Fin (2^k)) (f : layer5.S → ℝ) :
    physical.costAt63 k s (Series.visitPrice f) i = 64 * pass63.quote (jobs63 s) i f := by
  unfold Series.costAt63 Upper.Task.quote jobs63
  by_cases h : i.val < 2^k/64
  · let j : Index63 k := ⟨i,h⟩
    rw [show physical.route k s i = some (link63 s j) from link_eq s j]
    rw [List.getElem?_eq_getElem (by simpa using h),List.getElem_ofFn]
    change 64 * Parents.rate (Series.visitPrice f) _ _ _ =
      64 * (kernel63 (link63 s j).1 (row s (source63 s j true)) (row s (source63 s j false))).eval f
    have e := kernel63_eq (row s (source63 s j true)) (row s (source63 s j false))
      (link63 s j).1 f
    unfold bill63 price63 at e
    have o := add_left_cancel e
    rw [row_mark,row_mark,source_eq,source_eq] at o
    exact congrArg ((64:ℝ) * ·) o
  · have e : physical.route k s i = none := by
      have n := mt (route_time s i).mp h
      cases a : physical.route k s i <;> simp [a] at n ⊢
    rw [e,List.getElem?_eq_none (by simpa using le_of_not_gt h)]
    simp [Tickets.cost]

theorem same_jobs {t : Sample k} (h : row s = row t) : jobs63 s = jobs63 t := by
  have e := physical.route_known k s (names63 h)
  have l (i : Index63 k) : link63 s i = link63 t i :=
    Option.some.inj (((link_eq s i).symm.trans (congrFun e i.val)).trans (link_eq t i))
  apply congrArg List.ofFn
  funext i
  have a (b) : source63 s i b = source63 t i b := by
    apply Fin.ext
    change ((link63 s i).2 b).val = ((link63 t i).2 b).val
    rw [l]
  simp only [job63,l,a,h]


end
end HeapBounds.HeldVisit.Physical

#print axioms HeapBounds.HeldVisit.Physical.quote63
#print axioms HeapBounds.HeldVisit.Physical.same_jobs
