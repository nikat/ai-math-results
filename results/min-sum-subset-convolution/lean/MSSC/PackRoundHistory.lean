import MSSC.PackRoundScratchBest
import MSSC.PackRoundStage

/-! Number the whole square of choices, starting at zero. A history
starts afresh for the current live mask. Neither the visible score
nor the index of the minimizer needs access to a list of false cuts. -/
namespace MSSC.Edition2.Rounds
open MSSC.FloorFilter MSSC.FloorFilter.Packed

abbrev Evaluator := Nat → List Lane → Select.Choice → Int

def side (n B : Nat) := upper B (radix (h n))
def trialsPerStep (n B : Nat) := side n B * side n B
def trial (n B i : Nat) := decode (side n B) (i+1)
def bestIndex (n B : Nat) (f : Select.Choice → Int) :=
  Scratch.winner (fun i => f (trial n B i)) (trialsPerStep n B)
def lane (n B : Nat) (f : Select.Choice → Int) : Lane :=
  (h n,trial n B (bestIndex n B f))

def history (n B : Nat) (f : Evaluator) : Nat → List Lane
  | 0 => []
  | j+1 => let cs := history n B f j
           lane n B (f j cs) :: cs

variable {n B i j C K : Nat} {g : DataSet C K} {live : Fin C → Bool}

theorem inside (u : i < trialsPerStep n B) : Inside (side n B) (trial n B i) :=
  (decode_spec (Nat.succ_pos _) u).1

theorem side_pos (n : Nat) (p : 0 < B) : 0 < side n B :=
  positive_upper _ _ p

theorem bestIndex_lt (n : Nat) (p : 0 < B) (f : Select.Choice → Int) :
    bestIndex n B f < trialsPerStep n B :=
  Scratch.winner_lt _ (Nat.mul_pos (side_pos n p) (side_pos n p))

theorem lane_min (n : Nat) (p : 0 < B) (f : Select.Choice → Int) :
    Minimizes (side n B) f (lane n B f).2 := by
  refine ⟨inside (bestIndex_lt n p f),?_⟩
  intro b v
  obtain ⟨lo,hi,eq⟩ := index_spec v
  have u : index (side n B) b-1 < trialsPerStep n B := by unfold trialsPerStep;omega
  have s := Scratch.winner_min (fun k => f (trial n B k)) u
  change f (lane n B f).2 ≤ f (decode (side n B) (index (side n B) b-1+1)) at s
  rwa [Nat.sub_add_cancel lo,eq] at s

theorem history_length (n B : Nat) (f : Evaluator) (j : Nat) :
    (history n B f j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [history,ih]

def Fits (n B : Nat) (cs : List Lane) :=
  ∀ a ∈ cs, a.1 = h n ∧ Inside (side n B) a.2

theorem history_fits (n : Nat) (p : 0 < B) (f : Evaluator) (j : Nat) :
    Fits n B (history n B f j) := by
  induction j with
  | zero => simp [history,Fits]
  | succ j ih =>
    intro b v
    rw [history] at v
    rcases List.mem_cons.mp v with rfl|r
    · exact ⟨rfl,(lane_min n p _).1⟩
    · exact ih _ r

theorem history_stage {f : Evaluator} {J : Nat} (p : 0 < B)
    (small : ∀ c u, (gap g c u).natAbs < 2^B)
    (cost : ∀ j, j < J → ∀ cs, Stage g live n j cs → Fits n B cs →
      ∃ r, ExactScores g cs live B (h n) r (f j cs)) :
    Stage g live n J (history n B f J) := by
  have run (j : Nat) (le : j ≤ J) : Stage g live n j (history n B f j) := by
    induction j with
    | zero => exact start ..
    | succ j ih =>
      have prev := ih (by omega)
      obtain ⟨r,spec⟩ := cost j le _ prev (history_fits n p f j)
      rw [history]
      exact prev.extend p small spec (lane_min n p _)
  exact run J (Nat.le_refl _)

end MSSC.Edition2.Rounds
