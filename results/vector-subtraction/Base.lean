import InsertionData
import GapProof

namespace Grundy.Cert
open Pack
theorem from49 : HasLaw 49 board49 := has_law verified49

theorem from51 : HasLaw 51 board51 :=
  fun i hi => batch_spec verified51 i (Nat.zero_le _) hi

theorem checked : Expand game 49 := insertion_base from49 from51 matched
#print axioms checked
end Grundy.Cert
