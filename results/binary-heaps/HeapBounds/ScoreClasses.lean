import HeapBounds.ScoreJoin
import HeapBounds.ScorePolynomial

/-!
# Exact inventory of the X, Z and V classes

The finite scores yield X and Z, while the remainder follows from
the independent count of all unreserved pairs.
-/
namespace HeapBounds.Truncation.Concrete.Boundary
open Inventory.Lower.ThirtyOne Finset
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

namespace Series

theorem coefficient_law (k : ℕ) :
    Score.extract k (fun q => law63.eval (s63 q)) = binMass k := by
  rw [funext joined_eq]
  have e : joined = fun q => (62/63)*polynomial q/(311/315) := by
    funext q
    unfold joined
    rw [product_eq]
  rw [e,Score.ex_div,Score.ex_mul,coefficient_eq,binMass]

end Series

theorem scoreX_probability : law63.probability scoreX = Pricing.x := by
  rw [Series.x_sum]
  simp only [Series.coefficient_law,Series.x_exact]

theorem scoreZ_probability : law63.probability scoreZ = Pricing.z := by
  rw [Series.z_sum,Series.coefficient_law,Series.z_exact]

theorem scoreV_probability : law63.probability scoreV = Pricing.v := by
  have h := score_mass
  rw [inventory_t_y.1,scoreX_probability,scoreZ_probability] at h
  unfold Pricing.v
  linarith

theorem inventory_x_z_v : law63.probability scoreX = Pricing.x ∧
    law63.probability scoreZ = Pricing.z ∧ law63.probability scoreV = Pricing.v :=
  ⟨scoreX_probability,scoreZ_probability,scoreV_probability⟩

theorem formationRight_exact :
    TermCheck.PrefixData.formationRight charges = plainCost pool5 :=
  formationRight_price scoreX_probability scoreZ_probability inventory_t_y.1

end
end HeapBounds.Truncation.Concrete.Boundary

#print axioms HeapBounds.Truncation.Concrete.Boundary.inventory_x_z_v
#print axioms HeapBounds.Truncation.Concrete.Boundary.formationRight_exact

