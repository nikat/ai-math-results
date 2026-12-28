import MSSC.Greedy
import MSSC.Pipeline
open MSSC MSSC.Mixed

-- Signed example. A zero multiplier is intentionally a useless probe.
def signedTest : Bool :=
  let f : Table 2 := fun a => [2,-4,3,1][a.val]!
  let g : Table 2 := fun a => [-1,5,-6,7][a.val]!
  let digits := [[Coordinate.mk 8 11 0 (by decide) (by decide)],
    [Coordinate.mk 8 13 5 (by decide) (by decide)]]
  let q := report 3 f g (simple 3 f g digits)
  (List.finRange 4).map (result 3 q) == [1,-5,-4,-10]

#eval show IO Unit from do
  unless signedTest do throw (IO.userError "signed modular test failed")

-- This calls the generated prime filter and chooses the smallest observed
-- passing count at each coordinate. It does not invoke an exact tail.
def greedyTest : Bool :=
  let f : Table 1 := fun a => [0,-1][a.val]!
  let g : Table 1 := fun a => [0, 1][a.val]!
  (List.finRange 2).map (Greedy.compute 1 f g) == [0,-1]

#eval show IO Unit from do
  unless greedyTest do throw (IO.userError "greedy filter test failed")
