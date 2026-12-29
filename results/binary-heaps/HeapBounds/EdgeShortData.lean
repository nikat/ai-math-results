import HeapBounds.EdgeShort

namespace HeapBounds.Truncation.Concrete.Count.Unique.Short
open Execute
set_option maxRecDepth 200000
set_option maxHeartbeats 30000000
set_option Elab.async false

theorem counts : base.length = 60 := by decide +kernel
theorem certify : full.all (valid full) = true := by decide +kernel

theorem enough (p : base.all test = true) : mergesCheck = true ∧ visitsCheck = true := by
  apply Unique.enough
  have q := restore certify p
  rw [full,List.all_cons,List.all_cons,Bool.and_eq_true,Bool.and_eq_true] at q
  exact q.2.2
end HeapBounds.Truncation.Concrete.Count.Unique.Short

#print axioms HeapBounds.Truncation.Concrete.Count.Unique.Short.enough
