import Global
import Sharpness

namespace Grundy
set_option autoImplicit false

theorem periodicity_if (hb : Expand game 41) (hw : SmallWindows)
    (m : Int) (hm : 1 ≤ m) :
    let b := 4*m+1
    let p := 4*b+2
    let r := b*(b+1)+4
    Periodic b p r := by
  have e : 4*m+1 = 2*(2*m+1)-1 := by omega
  have hl : 3 ≤ 2*m+1 := by omega
  apply global_window hl e rfl _ (all_windows hb hw _ hl (by omega)).tests
  rw [show 4*m+1+1 = 2*(2*m+1) by omega]

theorem sharpness_if (hb : Expand game 41) (hw : SmallSharp)
    (m : Int) (hm : 1 ≤ m) :
    let b := 4*m+1
    let p := 4*b+2
    let r := b*(b+1)+4
    let z := (b+2)*(2*m+1)+b-1
    Sharp b p r z := by
  have e : 4*m+1 = 2*(2*m+1)-1 := by omega
  have hl : 3 ≤ 2*m+1 := by omega
  apply physical_witnesses e rfl _ rfl (all_witnesses hb hw _ hl (by omega))
  rw [show 4*m+1+1 = 2*(2*m+1) by omega]

#print axioms periodicity_if
#print axioms sharpness_if
end Grundy
