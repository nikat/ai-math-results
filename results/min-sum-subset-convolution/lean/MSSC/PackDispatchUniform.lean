import MSSC.PackDispatchOne
import MSSC.PackCorrectionRun
import MSSC.PackRefundPriceBudget
import MSSC.PackCandidateInput

/-! The lane count and the precision of a uniform filter are fixed
by the round. The same allowances therefore cover each candidate and
the final corrected trial, for every permutation of a fixed profile. -/
namespace MSSC.Edition2.Profile.Fixed.Order
noncomputable section
open MSSC.Edition2.Dense MSSC.FloorFilter

variable {D : Design} {c digit : ℕ} {F : Fixed D c digit} (v : Order F)

theorem uniform_price (t : Trial) (j : ℕ)
    (step : j ≤ Rounds.jMax v.profile.n v.profile.K)
    (u : Rounds.Uniform v.profile.n j t.cs) :
    (v.dispatch j).charge t v.profile.localZone (Rounds.d v.profile.n j) digit
      (2^F.base.phi) ≤ 3*v.profile.passCost digit := by
  rw [Dispatch.charge,u.precision,u.len]
  have dispatch : (v.dispatch j).price (Rounds.e v.profile.n j) j digit
      (2^F.base.phi) ≤ v.profile.passCost digit :=
    (v.profile.dispatch_price v.slots v.ok step digit).trans (v.profile.pass_dispatch digit)
  have refund : (v.dispatch j).v.refundCost v.profile.localZone j (Rounds.d v.profile.n j) ≤
      v.profile.passCost digit :=
    (v.profile.refund_price v.slots v.ok step).trans (v.profile.pass_refund digit)
  omega

theorem uniform_space (hc : 2 ≤ c) (t : Trial) (j : ℕ)
    (step : j ≤ Rounds.jMax v.profile.n v.profile.K)
    (u : Rounds.Uniform v.profile.n j t.cs) {base dest : ℕ}
    (room : base + (F.dispatchSpace v.profile.n+1) ≤ dest) :
    base + (v.dispatch j).v.scanSpace < dest ∧
      (v.dispatch j).Space (Packed.bits t.cs) t.cs.length digit (2^F.base.phi) F.K base dest ∧
      Rounds.d v.profile.n j ≤ Tags.gain t.cs := by
  refine ⟨?_,?_,u.gain⟩
  · have bound : (v.dispatch j).v.scanSpace ≤ F.dispatchSpace v.profile.n :=
      F.refund_buffers (s:=v.profile) rfl v.slots v.ok (v.tau j)
    omega
  · rw [u.precision,u.len]
    exact F.dispatch_space hc (s:=v.profile) rfl v.slots v.ok step (by omega)

end
end MSSC.Edition2.Profile.Fixed.Order
