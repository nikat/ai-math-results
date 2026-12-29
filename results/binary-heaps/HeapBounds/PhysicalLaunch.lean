import HeapBounds.PhysicalFollow

/-! Joint execution and exact normalized mean, from the first comparison through an arbitrary priced continuation on the six-level frontier. -/
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Truncation Truncation.Concrete Truncation.Concrete.Boundary Upper Upper.Realization
open Inventory.Lower.Sorting Inventory.Lower.Sorting.Parents
open scoped Classical
noncomputable section
set_option maxHeartbeats 320000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest
open HeldSites HeldSites.Calendar HeldSites.Calendar.Matching Inventory
open Inventory.Lower.Sorting.Parents.Tickets
local instance : Fintype State := alphabet
set_option linter.concreteInstances false
attribute [local instance] Routed.states Routed.starts

variable {k : ℕ} [LinearOrder State]


variable (hk : 6 ≤ k) (w : List Out63 → Prog) (f : List layer5.S → ℝ) (hw : Priced k w f)

open Inventory.Lower (norm units)
open Inventory.Lower.Sorting.Runs (birth)

include hk hw in
theorem run63 :
    ∃ p : Prog, (∀ s : Sample k, (objective k).correct s p) ∧
      ∀ s : Sample k, (p.cost (value s) : ℝ) =
        birth (norm physical.charges) k s * 2^k / 32 + (follow63 w s).cost (value s) := by
  obtain ⟨q,hq⟩ := initial_cmd (by omega : 5 ≤ k)
  refine ⟨q (route63 w),?_,?_⟩
  · intro s
    obtain ⟨l,e,u,_⟩ := hq s
    obtain ⟨a,b⟩ := follow_ok w f hk hw s
    constructor
    · erw [e.out,route63_eq]
      exact a
    · apply Adaptive.uses_of_trace
      erw [e.log,route63_eq]
      exact u.join (labels_used b)
  · intro s
    obtain ⟨l,e,_,u⟩ := hq s
    rw [e.cost,route63_eq,Nat.cast_add,← u,units,div_mul_cancel₀ _ (by positivity)]
    ring

theorem combined63 (s : Sample k) :
    birth (norm physical.charges) k s * 2^k / 32 + (batch63 s).fee =
      Series.build63 k s * 2^k / 64 := by
  rw [Series.build63,fee63,add_mul,div_mul_cancel₀ _ (by positivity)]
  ring

include hk hw in
theorem launch63 :
    ∃ p : Prog, (∀ s : Sample k, (target k (2^k-1)).correct s p) ∧
      mean (2^k-1) p / (2:ℝ)^k = Inventory.avg (Series.build63 k) / 64 +
        Inventory.avg (fun s : Sample k => f (marks63 s)) / (2:ℝ)^k := by
  obtain ⟨p,b,c⟩ := run63 hk w f hw
  refine ⟨p,b,?_⟩
  have u : (∑ s : Sample k, (p.cost (value s) : ℝ)) =
      ∑ s : Sample k, (Series.build63 k s * 2^k / 64 + f (marks63 s)) := by
    rw [sum_congr rfl (fun s _ => c s),sum_add_distrib,follow_sum w f hk hw,← sum_add_distrib]
    refine sum_congr rfl ?_
    intro s _
    rw [← add_assoc,combined63]
  change ((∑ s : Sample k, (p.cost (value s) : ℝ)) / (Fintype.card (Sample k) : ℝ)) / (2:ℝ)^k = _
  rw [u,sum_add_distrib]
  simp_rw [show ∀ x : ℝ, x / 64 = x * (64:ℝ)⁻¹ from fun _ => div_eq_mul_inv _ _]
  rw [← sum_mul,← sum_mul]
  unfold Inventory.avg
  have pos : (2:ℝ)^k ≠ 0 := by positivity
  have card : (Fintype.card (Sample k):ℝ) ≠ 0 := by positivity
  field_simp

end
end HeapBounds.HeldVisit.Physical


#print axioms HeapBounds.HeldVisit.Physical.launch63
