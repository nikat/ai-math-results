import GrundyPeriodicity
import GrundyInsertion

/-! Negative controls. A single corrupted bit must be detected by each check.
    The production proofs do not depend on this file. -/
namespace Grundy.Pack
set_option maxHeartbeats 0

def corrupt (t : Tree) (i k : Nat) : Tree :=
  let r := t.get i
  let changed : Row := ⟨r.a ^^^ (1 <<< k), r.b⟩
  .node i t (.node (i+1) (.leaf changed) t)

-- X = Y = 0, i = j = 0 in the original coordinates of the table.
example : checkRow 3 (corrupt board3 10 (pos 5 10 0 0)) 10 = false := by decide +kernel
-- Exactly on the line y = x + 2.
example : testA 3 (corrupt board3 10 (pos 5 10 0 2)) 10 = false := by decide +kernel
-- At the lower index corner of the second window condition.
example : testB 3 (corrupt board3 12 (pos 5 12 0 0)) 12 = false := by decide +kernel
-- The first of the four sharpness witnesses.
example : corners 3 (corrupt board3 14 (pos 5 13 2 0)) = false := by decide +kernel
-- With the first legal point corrupted, even cut zero detects a mismatch.
example : checkGap (corrupt board49 10 (pos 101 10 0 0)) board51 10 = false := by
  decide +kernel
end Grundy.Pack
