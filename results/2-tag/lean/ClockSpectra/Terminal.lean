import ClockSpectra.TerminalTurn

/-! Total decision when both productions omit the upper index. -/
namespace ClockSpectra.Terminal
open Profile

def classify (P : Rules) : Label :=
  match status (P 1) 1 with
  | .dead => deleted P 1
  | .silent => trivialAbove P 0
  | .turn => overTurn P
  | .flip ν => above P 0 ν

theorem classify_correct {P : Rules} (he : P 2 = []) (h1 : 0 ∉ P 1) (h0 : 0 ∉ P 0) :
    Settled P (classify P) 9 := by
  have hall (i) : Only 1 (P i) := by
    intro a ha
    have hn : 0 ∉ P i := by
      rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
      · exact h0
      · exact h1
      · simp [he]
    have : a ≠ 0 := fun e => hn (e ▸ ha)
    omega
  have hs := status_correct he (hall 1)
  unfold classify
  cases hx : status (P 1) 1 <;> rw [hx] at hs
  · exact deleted_case he hs
  · exact silent_case he hall hs
  · exact turn_case he hall hs.1 hs.2
  · exact simple_case he (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2)
      hs (simple_power he (hall 0) hs) (simple_power he (hall 1) hs)

end ClockSpectra.Terminal
