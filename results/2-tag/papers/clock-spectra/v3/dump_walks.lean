import ClockSpectra.SectionBound

/-! Evaluate the executable tests on letter rows supplied by check_walks.py.
The input order for the three coefficients is σ, κ, ρ, as in primitive.py. -/
open ClockSpectra

private def indices (s : String) := s.toList.map fun c => c.toNat - 'A'.toNat

private def query (line : String) : String := Id.run do
  let fields := line.splitOn ","
  let rows := (fields.drop 1).map indices
  let flags := fields[0]!.toList.map (· == '1')
  let row (i : Nat) := rows[i]?.getD []
  let bits (answers : List Bool) := String.ofList (answers.map fun b => if b then '1' else '0')
  if flags.length == 3 then
    let letters := List.range rows.length
    return bits (letters.map (SectionLaw.tokenTest row flags[2]! flags[1]! flags[0]! letters))
  let vertices := List.range flags.length
  return bits (vertices.map (SumSystem.test vertices
    (fun i x => row (2*i+x.toNat)) (fun i => flags[i]!)))

def main : IO Unit := do
  let source ← (← IO.getStdin).readToEnd
  for line in source.splitOn "\n" do
    unless line.isEmpty do IO.println (query line)
