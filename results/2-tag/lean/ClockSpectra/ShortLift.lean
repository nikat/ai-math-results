import ClockSpectra.LiftCheck

namespace ClockSpectra.Lift

def shortCases : List Cert := [
  ⟨([0],[0,1],[2,1,2]), 0x7878000⟩,
  ⟨([0],[0,1,2],[2,1]), 0x18⟩,
  ⟨([0],[0,2],[2,0,2]), 0x18⟩,
  ⟨([0],[0,2,1],[1,2]), 0x19⟩,
  ⟨([0],[1,0,1],[1,1]), 0x28000⟩,
  ⟨([0,1],[0],[2,1,2]), 0x7879e00⟩,
  ⟨([0,1,0],[2,2],[1]), 0x2⟩]

set_option maxHeartbeats 24000000 in
theorem shortCases_ok : shortCases.all Cert.check = true := by decide +kernel

end ClockSpectra.Lift
