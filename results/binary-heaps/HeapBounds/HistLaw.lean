import HeapBounds.HistMean
import HeapBounds.HistWinner
import HeapBounds.HistRest
import HeapBounds.HistLoser

namespace HeapBounds.Truncation.Concrete.Count.Serial.Hist
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

theorem all (g : Group) : ok g = true := by
  cases g
  · exact left
  · exact right
  · exact rest
  · exact picked
  · exact opened
  · exact winner
  · exact loser

theorem formula (g : Group) (f : S31 → ℝ) :
    (size g : ℝ) * value g f = eval f (rows g) := by
  obtain ⟨r,e,h⟩ := Stake.witness (x:=build g) (p:=fun r => same r (rows g)) (all g)
  rw [← eq_of_same h]
  exact build_ok g f e

#print axioms HeapBounds.Truncation.Concrete.Count.Serial.Hist.formula

end
end HeapBounds.Truncation.Concrete.Count.Serial.Hist
