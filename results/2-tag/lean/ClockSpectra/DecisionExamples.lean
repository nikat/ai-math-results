import ClockSpectra.Cap3

/-! Regression tests for the public decision interface. -/
namespace ClockSpectra.Decision
open Pump

set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

example : recognize (table ([0],[0,1,2],[1,2])) = some .IV := by decide +kernel
example : recognize (table ([0],[0,2,1],[2,1])) = some .I := by decide +kernel
example : recognize (table ([1,1,2],[0,0],[2])) = some .II := by decide +kernel
example : recognize (table ([0,1],[2],[1,0,0,1])) = some .II := by decide +kernel

/-- Unequal split rows with equal directed gaps in the original ordering. -/
theorem affine_example :
    recognize (table ([0,1,2],[0,1,2,2],[2])) = some .IV := by decide +kernel

/-- The nonaffine inverse branch. Its period does not divide twice
the difference of the two row lengths. -/
theorem inverse_example :
    recognize (table ([0,2,2,1,2],[1,2,2,2,2,0],[2])) = some .II := by decide +kernel

/-- Each of the eight copy witnesses reaches the connected lookup. -/
theorem pair_route : pairs.all (fun t =>
    let P := table t.1
    (basic.run P).isNone && (mixed.renamed.run P).isNone &&
    (extra.renamed.run P).isNone && (source.renamed.run P).isNone &&
    (smallTables.renamed.run P).isNone && (onConnected.run P == some .I) &&
    (recognize P == some .I)) = true := by decide +kernel

/-- Reassigning the two BBB rows leaves the 238 keys distinct. -/
theorem ledger_unique : (ledger.map Prod.fst).eraseDups.length = 238 := by decide +kernel
end ClockSpectra.Decision
