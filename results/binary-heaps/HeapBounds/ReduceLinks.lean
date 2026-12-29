import HeapBounds.ReduceRows

/-! The matching table rows and both cross products are checked in
the kernel. No equality of transition costs is presumed here. -/
namespace HeapBounds.Truncation.Concrete.Count.Reduce
open TermCheck.Payload
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option Elab.async false

def ordinaryRows := baseData5.filter needed
def adaptiveRows := adaptiveData5.filter needed

theorem row_counts : ordinaryRows.length = 213 ∧ adaptiveRows.length = 173 := by
  decide +kernel

theorem ordinary_links : baseData5.all (linked baseData5) = true := by
  decide +kernel

theorem adaptive_links : adaptiveData5.all (linked adaptiveData5) = true := by
  decide +kernel

end HeapBounds.Truncation.Concrete.Count.Reduce

#print axioms HeapBounds.Truncation.Concrete.Count.Reduce.ordinary_links
#print axioms HeapBounds.Truncation.Concrete.Count.Reduce.adaptive_links
