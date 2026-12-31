import MSSC.ExactRoundRAM
import MSSC.ExactReadout
import MSSC.ExactSlack
import MSSC.ExactTape

/-! The dense masked score may replace the full event score for
each RAM trial. The only reports used explicitly are those of the
current map. -/
namespace MSSC.ExactFilter.Readout
open Joint Covering

variable {n : Nat}

def scored (r : Roles) (E : ProbeCell.Encode n) (cells : List (ProbeCell n))
    (last D G A m Q q : Nat) : Option Nat :=
  let g := genuine r E cells G
  let P := moving r E cells 0
  let rest := future r E cells last
  let read := row r E (Q*q)
  if m * (cells.map fun x => (read x).reported).sum ≤ A * P.cap then
    some (denseScore D g P rest cells read)
  else none

theorem scored_eq (r : Roles) (E : ProbeCell.Encode n) (cells : List (ProbeCell n))
    (last : Nat) (h : ProbeCell.Admissible r cells last) (D G A m Q : Nat) :
    scored r E cells last D G A m Q =
      capped D A m Q (genuine r E cells G) (moving r E cells 0) (future r E cells last) := by
  rw [capped_eq]
  funext q
  exact (test_eq r E cells last h D G A m Q q).symm

theorem scored_pick (r : Roles) (E : ProbeCell.Encode n) (cells : List (ProbeCell n))
    (last : Nat) (h : ProbeCell.Admissible r cells last) (D G B A m Q u : Nat) :
    ((scan (scored r E cells last D G A (m*u) Q) (limit (B*u))).getD (0,0)).1 =
      pick D B A m Q u (genuine r E cells G) (moving r E cells 0) (future r E cells last) := by
  rw [scored_eq r E cells last h,capped_pick]

end MSSC.ExactFilter.Readout
