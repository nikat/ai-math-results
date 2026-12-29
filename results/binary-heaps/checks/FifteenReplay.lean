import HeapBounds.Winner

/-!
# Integer replay of the fifteen-key balance condition

The two flag triples and the observed path give 8 * 8 * 2 * 2 * 4
indicator tests. Every permutation has one winning seven, one relative
order in each seven, six positions of the winner below the old maximum,
and one insertion position. With ranks counted from the bottom the
maximum is at 13. Position 14 puts the free key above that maximum.

This is a grouped executable enumeration. Its equivalence to Counts,
including the combinatorial bijection, is not a Lean theorem.
-/
open HeapBounds.Seven HeapBounds.Seven.Path

def selections : List Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | x :: xs, r+1 =>
    (selections xs r).map (x :: ·) ++ selections xs (r+1)

def ascents (j : Nat) (choices : List (List Nat)) : Array Nat := Id.run do
  let mut count := #[0,0,0,0]
  for s in choices do
    let tripleRoot := s[5]!
    let highLeaf := s[j]!
    for i in [:15] do
      let branch := if i > 13 then 0 else if i > tripleRoot then 1
        else if i > highLeaf then 2 else 3
      count := count.modify branch (· + 1)
  return count

def main : IO Unit := do
  let choices := selections (List.range 13) 6
  unless choices.length == 1716 && inputs.all shapeCheck do
    throw (IO.userError "Unexpected winning path or placement count")
  let rises := (Array.range 5).map (fun j => ascents j choices)
  let mut ns := Array.replicate 8 0
  let mut profiles := Array.replicate (8 * 2 * 5) 0
  for w in inputs do
    let b := build w
    ns := ns.modify (flags b) (· + 1)
    let i := (2 * flags b + (winner b).toNat)*5 + leaf b
    profiles := profiles.modify i (· + 1)
  let mut total := 0
  let mut checks := 0
  let mut positive := 0
  for a in [:8] do
    for b in [:8] do
      let count := ns[a]! * ns[b]! * 2 * choices.length * 15
      for left in [false,true] do
        let w := if left then a else b
        let loser := if left then b else a
        for first in [false,true] do
          let dir := if w < 4 then 1 else if first then 2 else 0
          for e in [:4] do
            let mut seen := 0
            for j in [1:5] do
              seen := seen + profiles[(2*w + first.toNat)*5+j]! * rises[j]![e]!
            seen := seen * ns[loser]!
            unless 60 * seen == count * dir * 2^e do
              throw (IO.userError s!"Balance failure {a} {b} {left} {first} {e}")
            total := total + seen
            checks := checks + 1
            if seen > 0 then positive := positive + 1
  unless total == 1307674368000 && checks == 1024 do
    throw (IO.userError "Incomplete coverage")
  IO.println s!"{checks} indicator checks, {positive} positive, {total} weighted orders OK"
