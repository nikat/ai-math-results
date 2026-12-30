import Lean
import Lean.Replay

/-! Replay the complete transitive proof closure, including each finite certificate.
    This script runs in a separate process. It does not import or run the candidate
    generator in the fresh environment. -/
open Lean

def viaInsertion : List Name :=
  [`Grundy.periodicity, `Grundy.sharpness, `Grundy.conjecture3_a2,
   `Grundy.periodicity_nat, `Grundy.sharpness_nat, `Grundy.thresholds,
   `Grundy.insertion, `Grundy.gap_six_all, `Grundy.diagonal_thresholds]

def roots : List Name :=
  viaInsertion ++ [`Grundy.diagonalStart_period, `Grundy.contraction, `Grundy.gap_six, `Grundy.mex_spec,
   `Grundy.sg_isSG, `Grundy.sg_unique]

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let clean ← importModules #[{module := `Init}, {module := `Std}] {}
  let project ← importModules #[{module := `GrundyPeriodicity}, {module := `GrundyInsertion}] {}
  let collect (starts : List Name) : IO (Std.HashMap Name ConstantInfo × Nat) := do
    let mut added : Std.HashMap Name ConstantInfo := {}
    let mut frontier := starts
    let mut thms := 0
    while !frontier.isEmpty do
      let n := frontier.head!
      frontier := frontier.tail!
      if [`Grundy.Pack.guess, `Grundy.Pack.asExpr, `Lean.ofReduceBool, `sorryAx,
          `Grundy.step, `Grundy.long_step, `Grundy.smaller_square, `Grundy.reduceD].contains n then
        throw (IO.userError s!"Unexpected dependency: {n}")
      if clean.contains n || added.contains n then continue
      let some ci := project.find? n | throw (IO.userError s!"Not found: {n}")
      if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Unsafe/partial: {n}")
      if let .axiomInfo _ := ci then throw (IO.userError s!"Unexpected project axiom: {n}")
      if let .thmInfo _ := ci then thms := thms + 1
      added := added.insert n ci
      for dep in ci.getUsedConstantsAsSet do frontier := dep :: frontier
      if let .inductInfo iv := ci then
        frontier := iv.all ++ iv.ctors ++ frontier
    return (added,thms)
  -- A separate traversal from each result checks the proof actually used.
  for root in viaInsertion do
    let (seen,_) ← collect [root]
    for n in [`Grundy.contraction_of_base, `Grundy.insertion_of_base, `Grundy.Cert.checked] do
      unless seen.contains n do throw (IO.userError s!"Missing dependency of {root}: {n}")
  for root in [`Grundy.periodicity, `Grundy.periodicity_nat, `Grundy.thresholds,
      `Grundy.conjecture3_a2, `Grundy.diagonal_thresholds] do
    let (seen,_) ← collect [root]
    for n in [`Grundy.two_edges, `Grundy.next_diag, `Grundy.next_slant, `Grundy.first_band] do
      unless seen.contains n do throw (IO.userError s!"Missing dependency of {root}: {n}")
  IO.println s!"All {viaInsertion.length} conclusions use the contraction proof."
  IO.println "All five periodicity conclusions use the two boundary tests."
  let (added,thms) ← collect roots
  IO.println s!"Replaying {added.size} declarations ({thms} theorems) over Init and Std."
  (← IO.getStdout).flush
  let verified ← Lean.Environment.replay added clean
  for n in roots ++ [`Grundy.Cert.checked, `Grundy.Cert.finite_windows, `Grundy.Cert.finite_sharp,
      `Grundy.Pack.matched, `Grundy.Pack.read_spec, `Grundy.Pack.insertion_base,
      `Grundy.find_cut, `Grundy.near_residues, `Grundy.first_failure,
      `Grundy.BandStep.next, `Grundy.carry_iff, `Grundy.diagonal_spec,
      `Grundy.all_windows, `Grundy.all_witnesses, `Grundy.Axis.two_drops, `Grundy.Axis.prev_drop,
      `Grundy.Axis.drop_ok, `Grundy.Axis.lift_gap, `Grundy.rank_drop, `Grundy.legal.predecessors] do
    unless !clean.contains n && verified.contains n do
      throw (IO.userError s!"Missing replayed theorem: {n}")
  for k in [0:21] do
    let n := Name.str `Grundy.Pack s!"verified{2*k+3}"
    unless added.contains n && verified.contains n do
      throw (IO.userError s!"Missing board proof: {n}")
  IO.println "PASS. All 21 boards, insertion comparisons and final theorems replayed."
