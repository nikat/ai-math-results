import ClockSpectra.SmallCaps
import ClockSpectra.CostLower
import ClockSpectra.SmallExamples

/-! Exact extrema at small caps and a lower bound at every larger cap. -/
namespace ClockSpectra.Cost

theorem worst_one : worst 1 = 7 := by
  obtain ⟨m,hm⟩ := SmallExamples.minimum7
  exact Nat.le_antisymm (worst_upper checked_small.1)
    ((worst_spec 1).2 7 ⟨SmallExamples.one,m,⟨rfl,by decide⟩,hm⟩)

theorem worst_two : worst 2 = 9 := by
  obtain ⟨m,hm⟩ := SmallExamples.minimum9
  exact Nat.le_antisymm (worst_upper checked_small.2)
    ((worst_spec 2).2 9 ⟨SmallExamples.two,m,⟨rfl,by decide⟩,hm⟩)

theorem small_and_lower :
    worst 0 = 1 ∧ worst 1 = 7 ∧ worst 2 = 9 ∧
    ∀ L, 3 ≤ L → max 19 (2*L-3) ≤ worst L :=
  ⟨worst_zero,worst_one,worst_two,worst_lower⟩

end ClockSpectra.Cost
