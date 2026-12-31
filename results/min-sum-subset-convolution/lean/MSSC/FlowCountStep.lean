import MSSC.FlowCurrent
import MSSC.FlowRoundBudget

/-! One fixed command for both intermediate and final counts. -/
namespace MSSC.RAM.Flow.Refine

def Step (c : Cmd) (T H W : Nat) {n : Nat} (β : Nat) (f g : Table n) : Prop :=
  ∀ k, k ≤ β → ∀ m, Current β k f g m → ∃ t l,
    l ≤ T ∧ Eval H W c m t l ∧ Counts W β k f g t

theorem Step.mono {c : Cmd} {T H W U I V n β : Nat} {f g : Table n}
    (step : Step c T H W β f g) (time : T ≤ U) (high : H ≤ I) (bits : W ≤ V) :
    Step c U I V β f g := by
  intro k hk m curr
  obtain ⟨t,l,le,ev,counts⟩ := step k hk m curr
  exact ⟨t,l,Nat.le_trans le time,ev.mono high bits,counts.mono bits⟩

end MSSC.RAM.Flow.Refine
