import HeapBounds.PhysicalRows
import HeapBounds.SortingTariff

/-! A 63-key join in the ambient posterior. A known second key is
present on both sides when a guarded merge is selected. -/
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


abbrev Out63 := labels5.Group
abbrev Next63 := Out63 → Prog

def fill (x r : ℕ) (u : l.Fork) (w : Next63) :=
  labels5.vacant program5 x r u w

def value63 (f : layer5.S → ℝ) (u : thirtyOne.Directed) :=
  (unsealed.vacant true u).price f

variable (t : Target) (c : Ctx) (x r : ℕ) (w : Next63) (f : layer5.S → ℝ)
variable (ok : labels5.onGroup t c w f)
include ok

theorem fill_ok (u : l.Fork) :
    t.Paid (c.plug (insert x (top r (l.forkOrder u)))) (fill x r u w)
      (value63 f (l.forkState u)) :=
  sound5.vacancy t c x r u w f ok

theorem branch63 (z : l.S) (g : l.Group) :
    t.Paid (c.plug (insert x (top r (pair (l.body z) (l.full g))))) (fill x r (.dir z g) w)
      ((Join.applyJoin (.inr (l.mark z,l.mark g.2))).price f) :=
  fill_ok t c x r w f ok (.dir z g)

def guard (x r p : ℕ) (k : l.K) (y q : ℕ) (j : l.K) (w : Next63) :=
  l.choose true p k y q j (fun u => fill x r u w)

theorem guard_ok (p : ℕ) (k : l.K) (y q : ℕ) (j : l.K) :
    t.Paid (c.plug (insert x (top r (race p y (l.rest k) (.top q (l.rest j))))))
      (guard x r p k y q j w)
      (((thirtyOne.form (Dist.point (l.dual k j)) true).tests 1).price f) := by
  let C := (c.snd (single x)).above r
  have a := Layout.choice_ok (l:=l) t C true p k y q j (fun u => fill x r u w) (value63 f)
    (fill_ok t c x r w f ok)
  apply a.change
  simp only [Step.price,Level.form,Level.selected,Dist.bind,Dist.point,Step.lift,Step.sample,
    Step.tests,Step.pay,Nat.cast_one,Level.bit,ite_true]
  rw [add_right_comm,← Dist.add]
  rfl


end
end HeapBounds.HeldVisit.Physical


#print axioms HeapBounds.HeldVisit.Physical.guard_ok
