import ClockSpectra.Lift
import ClockSpectra.PumpList

namespace ClockSpectra.Lift
open Pump Profile

/-- Number vertices in breadth-first order, starting at zero. On each
level the first input bit is the least significant. -/
def nodes (mask : Nat) : Nodes :=
  (List.range 5).flatMap fun j => (List.range (2^j)).filterMap fun x =>
    if mask.testBit (2^j-1+x) then some ((List.range j).map x.testBit) else none

/-- Search only. Soundness uses closure of the returned list, independently
of the search order, masks and fuel. -/
def collect (P : Rules) : Nat → List State → List State → List State
  | 0, _, seen => seen
  | _+1, [], seen => seen
  | n+1, s::todo, seen =>
    let more := (List.finRange 3).foldr (fun i q =>
      let t := step P s i
      if has (s::seen) t || has q t then q else t::q) todo
    collect P n more (s::seen)

structure Cert where
  rules : Triple
  mask : Nat

def Cert.check (e : Cert) :=
  let P := table e.rules
  let S := nodes e.mask
  good P S (collect P 64 [(S,false)] [])

theorem Cert.sound {e : Cert} (h : e.check = true) : HasClass (table e.rules) .I := by
  apply Binary.classI
  intro hp
  obtain ⟨n,hn,hm⟩ := (pulse_iff_consecutive _).mp hp
  have := even h hn
  have := even h hm
  omega

end ClockSpectra.Lift
