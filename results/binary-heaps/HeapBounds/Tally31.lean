import HeapBounds.Chart31

namespace HeapBounds.Truncation.Concrete.Boundary.Marginal
open Inventory.Lower.ThirtyOne
open Inventory.Lower.Fifteen.Allocation (ready_law)
noncomputable section
set_option maxHeartbeats 20000000
set_option maxRecDepth 6000

theorem good_eval : law31.eval good = 8021/9765 := by
  have he : value 1 0 = good := by funext x; simp [value]
  rw [← he,tally_eq]
  norm_num [tally,combine,ready_law,rate,pairRate,initial,orient,skipValue,openValue,
    afterThigh,afterTlow,fairExtra,extra,afterLow,mark,nextKnown,known,doDelay]

theorem bad_eval : law31.eval bad = 671/60543 := by
  have he : value 0 1 = bad := by funext x; simp [value]
  rw [← he,tally_eq]
  norm_num [tally,combine,ready_law,rate,pairRate,initial,orient,skipValue,openValue,
    afterThigh,afterTlow,fairExtra,extra,afterLow,mark,nextKnown,known,doDelay]

end
end HeapBounds.Truncation.Concrete.Boundary.Marginal

#print axioms HeapBounds.Truncation.Concrete.Boundary.Marginal.good_eval
#print axioms HeapBounds.Truncation.Concrete.Boundary.Marginal.bad_eval

