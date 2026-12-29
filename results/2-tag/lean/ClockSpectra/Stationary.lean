import ClockSpectra.StationaryCore

/-!
Certificates for the ten deterministic and eight lattice representatives.
The two vector entries are F and F composed with the count transition.
-/
namespace ClockSpectra.Stationary
open Profile Pump

def certificates : List (Triple × Cert) := [
  (([1,1],[2],[0,0,2]), ⟨(-1,0,1), (0,1,-1), 1,2,1,-1,3,1,-1⟩),
  (([1,1],[2],[2,0,0]), ⟨(-1,0,1), (0,1,-1), 1,2,1,-1,3,1,-1⟩),
  (([1],[2,2],[0,0,1]), ⟨(-1,1,0), (1,0,-1), 2,2,1,0,3,-1,1⟩),
  (([1],[2,2],[1,0,0]), ⟨(-1,1,0), (1,0,-1), 2,2,1,0,3,-1,1⟩),
  (([1],[2,2],[0,2,0]), ⟨(-1,0,1), (0,2,-1), 1,2,-3,1,5,1,2⟩),
  (([1],[0,2,0],[0,0,0,0]), ⟨(0,-1,2), (-1,2,0), 2,2,-2,-2,7,3,1⟩),
  (([1],[2],[0,0,0,0,1,1]), ⟨(-1,1,0), (1,0,-2), 2,2,0,-2,5,-1,-2⟩),
  (([1],[2],[1,1,0,0,0,0]), ⟨(-1,1,0), (1,0,-2), 2,2,0,-2,5,-1,-2⟩),
  (([1],[2],[0,1,0,0,1,0]), ⟨(-1,1,0), (1,0,-2), 2,2,0,-2,5,-1,-2⟩),
  (([1],[2],[1,0,0,0,0,1]), ⟨(-1,1,0), (1,0,-2), 2,2,0,-2,5,-1,-2⟩),
  (([1],[1,2],[2,0,0]), ⟨(-2,1,1), (1,2,-3), 0,1,1,0,3,-1,0⟩),
  (([1],[2,1],[0,0,2]), ⟨(-2,1,1), (1,2,-3), 0,1,1,0,3,-1,0⟩),
  (([1],[0,2],[1,0,0,1]), ⟨(-2,3,-2), (3,-4,2), 2,1,3,0,5,-2,0⟩),
  (([1],[2,0],[1,0,0,1]), ⟨(-2,3,-2), (3,-4,2), 2,1,3,0,5,-2,0⟩),
  (([1],[2],[1,0,0,2]), ⟨(-2,1,1), (1,1,-2), 1,1,1,0,3,-1,0⟩),
  (([1],[2],[2,0,0,1]), ⟨(-2,1,1), (1,1,-2), 1,1,1,0,3,-1,0⟩),
  (([2],[0,2],[1,1,0]), ⟨(-1,2,-1), (-1,-2,3), 2,1,-1,0,3,1,0⟩),
  (([2],[2,0],[0,1,1]), ⟨(-1,2,-1), (-1,-2,3), 2,1,-1,0,3,1,0⟩)]

def test (e : Triple × Cert) : Bool := decide (Valid (table e.1) e.2)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem verified : certificates.all test = true := by decide +kernel

def check (P : Rules) : Bool := certificates.any (fun e => raw P == e.1)

theorem check_sound {P : Rules} (h : check P = true) : HasClass P .I := by
  obtain ⟨e,he,heq⟩ := List.any_eq_true.mp h
  have hv : Valid (table e.1) e.2 := of_decide_eq_true (List.all_eq_true.mp verified e he)
  rw [← (beq_iff_eq.mp heq),raw_spec] at hv
  exact valid_sound hv

end ClockSpectra.Stationary
