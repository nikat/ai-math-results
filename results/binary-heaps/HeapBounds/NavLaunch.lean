import HeapBounds.NavBase

/-! Existence of a comparison program from the first comparison
to the finished heap, for any three scheduling rules. The only
remaining numerical term is the average of the three rule prices. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Truncation.Routing
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest


open Inventory Inventory.Pairing

open Inventory.Lower.Sorting Inventory.Lower.Sorting.Parents
open Realization Boundary
open HeldVisit.Physical (Out63 pass63 after63 Priced)
set_option linter.concreteInstances false

namespace Wake

variable [Fintype Shelf.base.live.a.S] [LinearOrder Shelf.base.live.a.S]
  [Fintype Shelf.base.next.live.a.S] [LinearOrder Shelf.base.next.live.a.S]
  [Fintype Shelf.base.next.next.live.a.S] [LinearOrder Shelf.base.next.next.live.a.S]
  (r : Rule Shelf.base) (t : Rule Shelf.base.next) (u : Rule Shelf.base.next.next)
  (d k : ℕ)

open HeldVisit.Physical (marks63 base63 first63 launch63)
open HeldSites.Calendar
local instance : Fintype Lower.Sorting.State := alphabet
variable [LinearOrder Lower.Sorting.State]

def premium :=
  Inventory.avg (fun s : Sample k => bill r t u d k (marks63 s)) / (2:ℝ)^k

theorem average_amount :
    Inventory.avg (fun s : Sample k => amount r t u d k (marks63 s)) / (2:ℝ)^k =
      base63 k + first63 k + premium r t u d k := by
  have h : (2:ℝ)^k ≠ 0 := by positivity
  unfold amount premium
  rw [Inventory.avg_add,Inventory.avg_add,Inventory.avg_const,add_div,add_div,
    mul_div_cancel_right₀ _ h,← first_avg]
  ring

theorem full_program (hk : k = d+9) :
    ∃ (z : Tree) (a : Prog), Perfect k z ∧ Fits z.keys.length z ∧
      Good z.keys.length z a ∧ mean z.keys.length a =
        (base63 k + Inventory.avg (Series.build63 k)/64 + first63 k +
          premium r t u d k) * (2:ℝ)^k := by
  obtain ⟨w,hw⟩ := priced_continuation r t u d k hk
  obtain ⟨a,h,e⟩ := launch63 (show 6 ≤ k by omega) w _ hw
  obtain ⟨z,hz,x,y,l⟩ := certify a h
  refine ⟨z,a,hz,?_⟩
  rw [l]
  refine ⟨x,y,?_⟩
  rw [average_amount] at e
  rw [← div_eq_iff (by positivity : (2:ℝ)^k ≠ 0),e]
  ring

#print axioms full_program
end Wake
end
end HeapBounds.Upper
