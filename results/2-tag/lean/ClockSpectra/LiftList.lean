import ClockSpectra.LiftCheck

namespace ClockSpectra.Lift

def liftCases : List Cert := [
  ⟨([1,1],[2],[0,2,0]), 0x280⟩,
  ⟨([1,1],[2],[0,0,1,1]), 0x2⟩,
  ⟨([1,1],[2],[0,1,1,0]), 0x2⟩,
  ⟨([1,1],[2],[1,0,0,1]), 0x2⟩,
  ⟨([1,1],[2],[1,1,0,0]), 0x2⟩,
  ⟨([1],[2,2],[0,1,0]), 0x2⟩,
  ⟨([1],[1,2],[0,2,0]), 0x7878006⟩,
  ⟨([1],[2,1],[0,2,0]), 0x7878006⟩,
  ⟨([1],[0,2,0],[1,2]), 0x7879e00⟩,
  ⟨([1],[0,2,0],[2,1]), 0x7879e00⟩,
  ⟨([1],[0,2],[0,0,1,0,0]), 0x2⟩,
  ⟨([1],[2,0],[0,0,1,0,0]), 0x2⟩,
  ⟨([1],[2],[0,0,1,1,0,0]), 0x28000⟩]

set_option maxHeartbeats 24000000 in
theorem liftCases_ok : liftCases.all Cert.check = true := by decide +kernel

end ClockSpectra.Lift
