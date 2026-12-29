import HeapBounds.ScoreBasis

/-!
# The product of the two score polynomials

The numerator is written in ordinary monomials. The identity with
the product is checked by the ring tactic before extracting the
coefficients through degree nine.
-/
namespace HeapBounds.Truncation.Concrete.Boundary.Series
open Inventory.Lower.ThirtyOne Finset
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

def polynomial (q : ℝ) :=
  (19496725248*q^1 +
  319059533856*q^2 +
  848391321792*q^3 +
  3641840444384*q^4 +
  8696840099376*q^5 +
  23972312591400*q^6 +
  38447563405188*q^7 +
  84008570541880*q^8 +
  119079579440490*q^9 +
  185933187188602*q^10 +
  193024173570114*q^11 +
  302692148026670*q^12 +
  205579073669580*q^13 +
  226225984527084*q^14 +
  176070398348244*q^15 +
  81302130817932*q^16 +
  44405486881968*q^17 +
  14873901841120*q^18 +
  6755811177072*q^19 +
  1520529920000*q^20 +
  487996512000*q^21 +
  78912000000*q^22 +
  20736000000*q^23) / (18309375*567590625)

def coefficient (k : ℕ) : ℝ :=
  (19496725248*(if k = 1 then 1 else 0) +
  319059533856*(if k = 2 then 1 else 0) +
  848391321792*(if k = 3 then 1 else 0) +
  3641840444384*(if k = 4 then 1 else 0) +
  8696840099376*(if k = 5 then 1 else 0) +
  23972312591400*(if k = 6 then 1 else 0) +
  38447563405188*(if k = 7 then 1 else 0) +
  84008570541880*(if k = 8 then 1 else 0) +
  119079579440490*(if k = 9 then 1 else 0) +
  185933187188602*(if k = 10 then 1 else 0) +
  193024173570114*(if k = 11 then 1 else 0) +
  302692148026670*(if k = 12 then 1 else 0) +
  205579073669580*(if k = 13 then 1 else 0) +
  226225984527084*(if k = 14 then 1 else 0) +
  176070398348244*(if k = 15 then 1 else 0) +
  81302130817932*(if k = 16 then 1 else 0) +
  44405486881968*(if k = 17 then 1 else 0) +
  14873901841120*(if k = 18 then 1 else 0) +
  6755811177072*(if k = 19 then 1 else 0) +
  1520529920000*(if k = 20 then 1 else 0) +
  487996512000*(if k = 21 then 1 else 0) +
  78912000000*(if k = 22 then 1 else 0) +
  20736000000*(if k = 23 then 1 else 0)) / (18309375*567590625)

theorem product_eq (q : ℝ) : Score.before q * Score.after q = polynomial q := by
  unfold Score.before Score.after polynomial
  ring

theorem coefficient_eq (k : ℕ) : Score.extract k polynomial = coefficient k := by
  change Score.extract k (fun q => polynomial q) = _
  simp only [polynomial,Score.ex_div,Score.ex_add,Score.ex_mul,Score.extract_pow]
  rfl

def binMass (k : ℕ) := (62/63)*coefficient k/(311/315)

theorem x_exact : ∑ k ∈ range 9, binMass k = Pricing.x := by
  norm_num [sum_range_succ,binMass,coefficient,Pricing.x]

theorem z_exact : binMass 9 = Pricing.z := by
  norm_num [binMass,coefficient,Pricing.z]

end
end HeapBounds.Truncation.Concrete.Boundary.Series

