import ClockSpectra.Pump

/-! Physical copy growth propagates through a connected production graph. -/
namespace ClockSpectra.Pump
open Profile

def pairTest (P : Rules) (w : W) (p : List Bool) (m n : Nat) : Bool :=
  connected P && (physical P).pairs w p m n

theorem pair_sound {P : Rules} {w : W} {p : List Bool} {m n : Nat}
    (h : pairTest P w p m n = true) : HasClass P .I := by
  obtain ⟨hc,ht⟩ := Bool.and_eq_true_iff.mp h
  exact Binary.classI (fun hp => (physical P).pairs_sound ht (all_bounded hc hp w))

end ClockSpectra.Pump
