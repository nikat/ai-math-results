import HeapBounds.ExactFee
import HeapBounds.VisitBoundary

/-! A pending seven-key child of a fifteen must be processed without
the delayed triple rule. The completion total by itself is insensitive
to this choice, whereas the high and low visit fees distinguish it. -/
namespace HeapBounds.Truncation.Concrete.Count.Cutoff
open Boundary
noncomputable section

def block : fifteen.S := .inr (.q (u,u) (sevenOf 2))
def fifteenCost : Costed fifteen := (Costed.tripleCost.next (by decide)).next (by decide)

theorem verified {x : ℝ} (p : Value x) (i j : ℕ) (hp : 0 < j)
    (h : check p.part i j = true) : x = (i:ℝ)/j := p.valid.symm.trans (checked h hp)

theorem fees :
    (fifteen.high true block).fee = 5 ∧
    (fifteen.low true block).fee = 7/2 ∧
    fifteen.finish block = 17/7 := by
  refine ⟨?_,?_,?_⟩
  · simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
      verified (fifteenCost.highFee true block) 5 1 (by decide) (by decide +kernel)
  · simpa only [Nat.cast_ofNat] using
      verified (fifteenCost.lowFee true block) 7 2 (by decide) (by decide +kernel)
  · simpa only [Nat.cast_ofNat] using
      verified (fifteenCost.endFee block) 17 7 (by decide) (by decide +kernel)

end
end HeapBounds.Truncation.Concrete.Count.Cutoff

#print axioms HeapBounds.Truncation.Concrete.Level.delayAtQ_height
#print axioms HeapBounds.Truncation.Concrete.Count.Cutoff.fees
