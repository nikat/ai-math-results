import HeapBounds.PairingProgramme

/-! Sufficiency of the two actual replenishments and the total
physical expenditure. The third pass needs no outgoing law. -/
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

open HeldVisit.Physical HeldSites.Calendar
local instance : Fintype Lower.Sorting.State := alphabet
variable [LinearOrder Lower.Sorting.State] [LinearOrder layer5.S] [LinearOrder layer6.S]
  [LinearOrder layer7.S]

open Filter Topology
variable (Q : Plan layer6.S) (R : Plan layer7.S)

def Spent : Prop :=
  ∀ᶠ k in atTop, ∃ (t : Tree) (p : Prog), Perfect k t ∧ Fits t.keys.length t ∧
    Good t.keys.length t p ∧ mean t.keys.length p = (prices initialPlan Q R k).f8 * (2:ℝ)^k

theorem from_passes (h : ToSeven initialPlan Q) (j : ToEight Q R)
    (pr : Spent Q R) :
    ∃ ρ ∈ Set.Icc (1.518976305912613:ℝ) 1.518976305944523,
      (∃ q : ℕ → Prog, (∀ n, AdmissibleAt n (q n)) ∧
        Tendsto (fun n : ℕ => mean n (q n) / (n:ℝ)) atTop (𝓝 ρ)) ∧
      limsup (fun n : ℕ => optCost n / (n:ℝ)) atTop ≤ ρ ∧
      ρ < 1.51898 ∧ Achievable 1.518977 := by
  have s := atSeven initial_supply h
  have t := atEight s j
  obtain ⟨a⟩ := (tests initialPlan Q R initial_supply s t).enough
  obtain ⟨i⟩ := enough_initial
  let L := prices initialPlan Q R
  have eq : (fun k => (L k).base - avg (Series.build63 k)/64) = base63 :=
    funext fun k => add_sub_cancel_right _ _
  have start : Routed.Initial (fun k => (L k).base - avg (Series.build63 k)/64)
      (fun k => (L k).a5) := by
    rw [eq]
    exact i
  apply (Routed.allBills (L:=L) Series.build63 Series.adjustment start a).conclude
  exact Filter.Eventually.mono pr fun k p => ⟨rfl,rfl,rfl,rfl,p⟩

end
end HeapBounds.Inventory.Pairing

#print axioms HeapBounds.Inventory.Pairing.from_passes
