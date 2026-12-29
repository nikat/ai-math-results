import HeapBounds.PairingAchieved

/-! The ledger of the finite schedules equals the mean cost of
programs that finish the entire heap. -/
namespace HeapBounds.Inventory.Pairing
open Lower Lower.Sorting Truncation Truncation.Concrete Transition
open Boundary hiding u
open Pricing
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option Elab.async false
set_option linter.concreteInstances false
attribute [local instance] Routed.states
open Exposure Upper.Wake
open scoped Classical
attribute [local instance] s6 s7 Routed.c5 Routed.c6 Routed.c7
set_option pp.maxSteps 3500

open Upper HeldVisit.Physical HeldSites.Calendar Filter
namespace ConcreteRun

attribute [local instance] small live5 live6 live7 ord5 ord6 ord7 out5 out6 upper5 upper6
variable [LinearOrder Lower.Sorting.State] [LinearOrder layer5.S]
    [LinearOrder layer6.S] [LinearOrder layer7.S]

def book (k : ℕ) := prices initialPlan x6.P x7.P k

theorem expense5 {k : ℕ} (hk : 9 ≤ k) :
    x5.amount (b5 k) k = (book k).g6 + (book k).a6 := by
  have h : b5 k = k-1-6 := by unfold b5 depth; omega
  rw [h,Rule.amount]
  unfold Policy.delta
  rw [avg_add]
  rfl

theorem expense6 {k : ℕ} (hk : 9 ≤ k) :
    x6.amount (b6 k) k = (book k).g7 + (book k).a7 := by
  have h : b6 k = k-1-7 := by unfold b6 depth; omega
  rw [h,Rule.amount]
  unfold Policy.delta
  rw [avg_add]
  rfl

theorem expense7 {k : ℕ} (hk : 9 ≤ k) :
    x7.amount (depth k) k = (book k).g8 + (book k).a8 := by
  have h : depth k = k-1-8 := by unfold depth; omega
  rw [h,Rule.amount]
  unfold Policy.delta
  rw [avg_add]
  rfl

theorem sum_book (k : ℕ) :
    (book k).f8 =
      base63 k + avg (Series.build63 k)/64 + first63 k +
        (((book k).g6 + (book k).a6) +
          (((book k).g7 + (book k).a7) + ((book k).g8 + (book k).a8))) := by
  change ((((book k).f5 + (book k).g6 + (book k).a6) + (book k).g7 + (book k).a7) +
    (book k).g8 + (book k).a8) = (book k).f5 + _
  simp only [add_assoc]

theorem spent : Spent x6.P x7.P := by
  filter_upwards [eventually_ge_atTop 9,surcharge] with k hk sh
  obtain ⟨z,a,hz,g,y,b⟩ := full_program x5 x6 x7 (depth k) k (by unfold depth; omega)
  refine ⟨z,a,hz,g,y,?_⟩
  change mean z.keys.length a = (book k).f8 * (2:ℝ)^k
  rw [b,sh,expense5 hk,expense6 hk,expense7 hk,sum_book]

end ConcreteRun
end
end HeapBounds.Inventory.Pairing
#print axioms HeapBounds.Inventory.Pairing.ConcreteRun.spent
