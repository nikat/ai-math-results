import InsertionData
import GapProof

namespace Grundy.Cert
open Pack
theorem from41 : HasLaw 41 board41 := has_law verified41

theorem from43 : HasLaw 43 board43 :=
  fun i hi => batch_spec verified43 i (Nat.zero_le _) hi

theorem checked : Expand game 41 := insertion_base from41 from43 matched
#print axioms checked
end Grundy.Cert
