import ClockSpectra

/-! Export the finite parts of the two classifiers for a row-by-row comparison.
This utility is separate from the proofs. -/
open ClockSpectra ClockSpectra.Pump ClockSpectra.Profile

private def lab (c : Label) : String := match c with
  | .I => "I" | .II => "II" | .III => "III" | .IV => "IV"
  | .V => "V" | .VI => "VI" | .VII => "VII"

private def word (w : W) : String :=
  String.ofList (w.map fun i => if i == 0 then 'A' else if i == 1 then 'B' else 'C')

private def bits (w : List Bool) : String :=
  String.ofList (w.map fun i => if i then '1' else '0')

private def triple (t : Triple) := String.intercalate "," [word t.1,word t.2.1,word t.2.2]

private def rowData (r : Row) :=
  String.intercalate "," [bits [r.root],word (r.l.map idx),word (r.r.map idx)]

private def route (g : Profile.Pair) :=
  if parityTest g then "parity" else if affine g then "affine"
  else if (lookup answers g).isSome then "lookup" else if Growth.powers g then "copies"
  else if trails g then "trail" else "missing"

def main : IO Unit := do
  IO.println s!"positive {word ClockSpectra.Exceptional.positive}"
  for (t,c) in Decision.ledger do
    IO.println s!"ledger {triple t} {lab c}"
  for t in WeightList.weights.flatMap WeightList.tables do
    IO.println s!"table {triple t} {lab (Decision.classify (table t))}"
  for (t,d) in growth do
    IO.println s!"trail {triple t} {d.rev} {word d.word} {bits d.bits} {d.count}"
  for (t,p,n) in Decision.pairs do
    IO.println s!"copies {triple t} {word t.2.1} {bits p} 2 {n}"
  for (name, ds) in [("signed",Lift.liftCases),("short",Lift.shortCases)] do
    for d in ds do
      let S := Lift.nodes d.mask
      IO.println s!"{name} {triple d.rules} {d.mask}"
      for (U,c) in Lift.collect (table d.rules) 64 [(S,false)] [] do
        let paths := String.intercalate "," (U.map fun p => if p.isEmpty then "_" else bits p)
        IO.println s!"orbit {triple d.rules} {c} {paths}"
  for g in criticalProfiles do
    let c := (check g).map lab |>.getD "missing"
    IO.println s!"profile {rowData g.a} {rowData g.b} {c} {route g}"
