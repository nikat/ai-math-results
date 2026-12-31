import GrundyPeriodicity
import GrundyInsertion

/-! Negative controls. The checks detect corrupted cells, including a suppressed failure.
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
-- At the start of the full-radius diagonal rows.
example : testB 3 (corrupt board3 12 (pos 5 12 0 0)) 12 = false := by decide +kernel
-- The two additional radii at j = 0 and j = 1.
example : testB 3 (corrupt board3 11 (pos 5 10 0 0)) 11 = false := by decide +kernel
example : testB 3 (corrupt board3 13 (pos 5 11 0 0)) 13 = false := by decide +kernel
-- Each family of failures includes a 2 versus 3 comparison. Flip
-- the first plane of a 3 to obtain 0, then the second to obtain 2.
def exchange (t : Tree) (i k : Nat) : Tree :=
  let r := t.get i
  let changed : Row := ⟨r.a ^^^ (1 <<< k), r.b ^^^ (1 <<< k)⟩
  .node i t (.node (i+1) (.leaf changed) t)
example : testFail 3 (exchange board3 12 (pos 5 10 4 2)) 12 = false := by decide +kernel
example : testFail 3 (exchange board3 14 (pos 5 11 4 2)) 14 = false := by decide +kernel
-- The first of the four sharpness witnesses.
example : corners 3 (corrupt board3 14 (pos 5 13 2 0)) = false := by decide +kernel
-- With the first legal point corrupted, even cut zero detects a mismatch.
example : checkGap (corrupt board41 10 (pos 85 10 0 0)) board43 10 = false := by
  decide +kernel
end Grundy.Pack
