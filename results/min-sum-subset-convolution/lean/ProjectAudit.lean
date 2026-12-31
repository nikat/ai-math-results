import Lean
import MSSC
import MSSCRates

/-!
Audit all imported project theorems, including private helpers and
generated lemmas. Module ownership also covers internal declaration names
whose first component is not the namespace of the library.
-/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut seen : Nat := 0
  let mut modules : NameSet := {}
  for (name, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[idx.toNat]!
    unless modName.getRoot == `MSSC || modName.getRoot == `MSSCRates do continue
    modules := modules.insert modName
    if let .axiomInfo _ := ci then
      logError m!"Project axiom {name} in {modName}"
    if ci.isTheorem then
      seen := seen + 1
      let deps ← Lean.collectAxioms name
      let extra := deps.filter fun d => !([`propext, `Quot.sound, `Classical.choice].contains d)
      unless extra.isEmpty do
        logError m!"Unexpected dependencies in {name} from {modName} via {extra}"
  if seen == 0 then throwError "No theorem declarations found"
  logInfo m!"Audited {seen} theorem declarations from {modules.toList.length} project modules."
