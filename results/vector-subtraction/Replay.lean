import Lean
import Lean.Replay

/-! Replay the complete transitive proof closure, including each finite certificate.
    This script runs in a separate process. It does not import or run the candidate
    generator in the fresh environment. -/
open Lean

def roots : List Name :=
  [`Grundy.periodicity, `Grundy.sharpness, `Grundy.conjecture3_a2,
   `Grundy.periodicity_nat, `Grundy.sharpness_nat, `Grundy.thresholds,
   `Grundy.gap_six, `Grundy.insertion, `Grundy.mex_spec,
   `Grundy.sg_isSG, `Grundy.sg_unique]

private inductive ReplayAction where
  | reject | skip | replay
  deriving BEq

-- A forbidden dependency can already be in Init or Std.
private def replayAction (n : Name) (known : Bool) : ReplayAction :=
  if [`Grundy.Pack.guess, `Grundy.Pack.asExpr, `Lean.ofReduceBool, `sorryAx].contains n then
    .reject
  else if known then .skip else .replay

#guard replayAction `sorryAx true == .reject
#guard replayAction `Lean.ofReduceBool true == .reject
#guard replayAction `Grundy.Pack.guess false == .reject
#guard replayAction `Grundy.Pack.asExpr false == .reject
#guard replayAction `Nat true == .skip
#guard replayAction `Grundy.periodicity_nat false == .replay

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let clean ← importModules #[{module := `Init}, {module := `Std}] {}
  let project ← importModules #[{module := `GrundyPeriodicity}, {module := `GrundyInsertion}] {}
  let mut added : Std.HashMap Name ConstantInfo := {}
  let mut frontier := roots
  let mut thms := 0
  while !frontier.isEmpty do
    let n := frontier.head!
    frontier := frontier.tail!
    match replayAction n (clean.contains n || added.contains n) with
    | .reject => throw (IO.userError s!"Unexpected dependency: {n}")
    | .skip => continue
    | .replay => pure ()
    let some ci := project.find? n | throw (IO.userError s!"Not found: {n}")
    if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Unsafe/partial: {n}")
    if let .axiomInfo _ := ci then throw (IO.userError s!"Unexpected project axiom: {n}")
    if let .thmInfo _ := ci then thms := thms + 1
    added := added.insert n ci
    for dep in ci.getUsedConstantsAsSet do frontier := dep :: frontier
    if let .inductInfo iv := ci then
      frontier := iv.all ++ iv.ctors ++ frontier
  IO.println s!"Replaying {added.size} declarations ({thms} theorems) over Init and Std."
  (← IO.getStdout).flush
  let verified ← Lean.Environment.replay added clean
  for n in roots ++ [`Grundy.Cert.checked, `Grundy.Cert.finite_windows, `Grundy.Cert.finite_sharp,
      `Grundy.Pack.matched, `Grundy.Pack.read_spec, `Grundy.Pack.insertion_base, `Grundy.reduceD,
      `Grundy.all_windows, `Grundy.all_witnesses] do
    unless !clean.contains n && verified.contains n do
      throw (IO.userError s!"Missing replayed theorem: {n}")
  for k in [0:25] do
    let n := Name.str `Grundy.Pack s!"verified{2*k+3}"
    unless added.contains n && verified.contains n do
      throw (IO.userError s!"Missing board proof: {n}")
  IO.println "PASS. All 25 boards, insertion comparisons and final theorems replayed."
