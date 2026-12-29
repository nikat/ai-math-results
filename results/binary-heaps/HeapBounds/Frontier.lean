import HeapBounds.Top63

/-! The prices below are evaluated on empirical ready inventories.
They are predictions. Identifying each prediction with a conditional
expectation for the comparison program is a separate step. -/
namespace HeapBounds.Inventory.Lower.ThirtyOne
open Fifteen Fifteen.Allocation
noncomputable section

open Filter Topology

def buildCount : Count := fun k s => readyBase k s +
  matchCost fee (ordinaryFee p13 p18) (ordinaryFee p13 p13) k s
def leftCount := matchCost left 0 0
def rightCount := matchCost right (ordinaryRight p13 p18) (ordinaryRight p13 p13)
def ordinaryCount := matchCost heldNext (pairNext 3 3) (pairNext 2 3)
def countA := matchCost aRight 0 0
def countB := matchCost bRight 0 0

theorem forecast31 : Forecast buildCount build :=
  ready_forecasts.1.add (forecast_match _ _ _)

theorem forecastLeft : Forecast leftCount leftMass := forecast_match _ _ _
theorem forecastRight : Forecast rightCount rightMass := forecast_match _ _ _
theorem forecastA : Forecast countA aMass := forecast_match _ _ _
theorem forecastB : Forecast countB bMass := forecast_match _ _ _
theorem forecastOrd : Forecast ordinaryCount ordinary := forecast_match _ _ _

theorem converges31 :
    Tendsto (fun k => avg (buildCount k)) atTop (𝓝 (8679843293/212388750)) ∧
    Tendsto (fun k => avg (leftCount k)) atTop (𝓝 (64/9765)) ∧
    Tendsto (fun k => avg (rightCount k)) atTop (𝓝 (2/315)) := by
  rw [← build_exact,← left_exact,← right_exact]
  exact ⟨forecast31.tracks.mean,forecastLeft.tracks.mean,forecastRight.tracks.mean⟩

theorem correction_linear (r a b : ℝ) :
    correction r a b =
    correction 1 0 0*r + correction 0 1 0*a + correction 0 0 1*b := by
  simp only [correction,fillB_eq,rightLow,rightHigh,rightOrd]
  ring

def estimate (C O R A B : Count) : Count := fun k s =>
  2*C k s + 1 + O k s + correction (R k s) (A k s) (B k s)

def predicted63 := estimate buildCount ordinaryCount rightCount countA countB

theorem forecast63 : Forecast predicted63 Truncation.b63 := by
  have h := (((forecast31.scale 2).add (.const 1)).add forecastOrd).add
    (((forecastRight.scale (correction 1 0 0)).add (forecastA.scale (correction 0 1 0))).add
      (forecastB.scale (correction 0 0 1)))
  convert h using 1
  · funext k s
    exact congrArg (_ + ·) (correction_linear _ _ _)
  · rw [← exact63,formation,correction_linear]

theorem converges63 :
    Tendsto (fun k => avg (predicted63 k)) atTop (𝓝 Truncation.b63) :=
  forecast63.tracks.mean

theorem surplus : rightMass ≤ leftMass := by rw [left_exact,right_exact]; norm_num

/-- Rounding or changes in the order of matching may remove some of
a right class. At most the unused part of the whole right pool is lost. -/
theorem selected_class {L R A S : Count} {x : ℝ}
    (l : Tracks L leftMass) (r : Tracks R rightMass) (a : Tracks A x)
    (loss : ∀ k s, |S k s - A k s| ≤ R k s - min (L k s) (R k s)) :
    Tracks S x := by
  have m := l.minimum r
  rw [min_eq_right surplus] at m
  have d := r.sub m
  rw [sub_self] at d
  apply a.combine (a := 1) (b := 1) d
  intro k s
  rw [one_mul,one_mul,sub_zero,add_comm]
  exact (abs_sub_le _ (A k s) _).trans (add_le_add
    ((loss k s).trans (le_abs_self _)) le_rfl)

/-- No independence is needed for the predictions, updates, or choice
of right partners. The two subclass counts can use any admissible rounding. -/
theorem selected63 {C O L R A B SA SB : Count}
    (c : Tracks C build) (o : Tracks O ordinary)
    (l : Tracks L leftMass) (r : Tracks R rightMass)
    (a : Tracks A aMass) (b : Tracks B bMass)
    (oa : ∀ k s, |SA k s - A k s| ≤ R k s - min (L k s) (R k s))
    (ob : ∀ k s, |SB k s - B k s| ≤ R k s - min (L k s) (R k s)) :
    Tracks (estimate C O (fun k s => min (L k s) (R k s)) SA SB) Truncation.b63 := by
  have m := l.minimum r
  rw [min_eq_right surplus] at m
  have h := (((c.scale 2).add (tracks_const 1)).add o).add
    (((m.scale (correction 1 0 0)).add ((selected_class l r a oa).scale
      (correction 0 1 0))).add ((selected_class l r b ob).scale (correction 0 0 1)))
  convert h using 1
  · funext k s
    exact congrArg (_ + ·) (correction_linear _ _ _)
  · rw [← exact63,formation,correction_linear]

end
end HeapBounds.Inventory.Lower.ThirtyOne
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.converges31
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.converges63
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.selected63

