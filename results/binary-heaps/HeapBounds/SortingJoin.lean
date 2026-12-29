import HeapBounds.SortingSelect
import HeapBounds.Paid63
import HeapBounds.HistKey

/-! Match the histograms of 31-key states. The ordering used for
the two cumulative floors may be any linear order. An ordered input
in the ordinary matrix has half the multiplicity of a matched one. -/
namespace HeapBounds.Inventory.Lower.Sorting
open Filter Topology Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false

open Truncation Truncation.Concrete Boundary

abbrev State := thirtyOne.S

def address (x : State) : Fin (2000 * (5*2000)) :=
  ⟨Truncation.Concrete.Count.Serial.Hist.key x,Truncation.Concrete.Count.Serial.Hist.addr_bound (a:=fifteen)
    Truncation.Concrete.Count.Serial.Hist.b15 Truncation.Concrete.Count.Serial.Hist.p15b x⟩

@[instance_reducible] def alphabet : Fintype State :=
  Fintype.ofInjective address (fun _ _ h => Truncation.Concrete.Count.Serial.Hist.key_inj (congrArg Fin.val h))

local instance : Fintype State := alphabet

structure Parents where
  population : Batch State
  bound : ∀ k s, total population k s ≤ 2^k/32

namespace Parents

variable (p : Parents)

def cuts : Candidates State := ⟨p.population,left31,right31,separate31,p.bound⟩

/- The order is a parameter of the matching pass. -/
set_option linter.concreteInstances false
variable [LinearOrder State]

def Correct := Law p.population law31 1

theorem left (h : p.Correct) :
    Law p.cuts.first (law31.given left31) (2/315) := by
  have e := p.cuts.first_law (d:=law31) h
    (show 0 < law31.probability right31 by rw [right_probability]; norm_num)
    (show law31.probability right31 ≤ law31.probability left31 by
      rw [right_probability,left_probability]; norm_num)
  rw [show law31.probability p.cuts.right = 2/315 from right_probability] at e
  exact e

theorem right (h : p.Correct) :
    Law p.cuts.second (law31.given right31) (2/315) := by
  have e := p.cuts.second_law (d:=law31) h
    (show 0 < law31.probability right31 by rw [right_probability]; norm_num)
    (show law31.probability right31 ≤ law31.probability left31 by
      rw [right_probability,left_probability]; norm_num)
  rw [show law31.probability p.cuts.right = 2/315 from right_probability] at e
  exact e

theorem remainder (h : p.Correct) : Law p.cuts.rest residual (311/315) := by
  apply p.cuts.rest_law (d:=law31) h
    (show 0 < law31.probability right31 by rw [right_probability]; norm_num)
    (show law31.probability right31 ≤ law31.probability left31 by
      rw [right_probability,left_probability]; norm_num)
  intro f
  rw [show law31.probability p.cuts.right = 2/315 from right_probability]
  exact Dist.match_three law31 left31 right31 separate31 left_probability right_probability f

def asPair (x y : State) : Join.Input :=
  .inl (asKnown thirtyOne default31 x,asKnown thirtyOne default31 y)

def principal (f : Join.Input → ℝ) : Count := fun k s =>
  2 * charge false p.cuts.first p.cuts.second (fun x y => f (asPair x y)) k s +
  charge true p.cuts.rest p.cuts.rest (fun x y => f (.inr (x,y))) k s

theorem forecast_principal (h : p.Correct) (f : Join.Input → ℝ) :
    Forecast (p.principal f) (Join.inputs.eval f) := by
  have a := (p.left h).product (p.right h) (by norm_num)
    (by rw [p.cuts.first_total]; exact p.cuts.pairs_bound)
    false (fun x y => f (asPair x y))
  have b := (p.remainder h).product (p.remainder h) (by norm_num)
    p.cuts.rest_bound true (fun x y => f (.inr (x,y)))
  have e := (a.scale 2).add b
  let u := (law31.given left31).eval fun x => (law31.given right31).eval fun y => f (asPair x y)
  let v := residual.eval fun x => residual.eval fun y => f (.inr (x,y))
  have z : Join.inputs.eval f = 2 * (2/315 * u) + 311/315 * v := by
    change (Prob.ratio 4 315 (by decide)).combine u v = _
    simp only [Prob.ratio,Prob.combine]
    push_cast
    ring
  rw [z]
  exact e

end Parents

end
end HeapBounds.Inventory.Lower.Sorting

#print axioms HeapBounds.Inventory.Lower.Sorting.Parents.forecast_principal
