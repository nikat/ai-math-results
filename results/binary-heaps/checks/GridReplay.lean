import Std

/-!
# Integer replay of the five routing grids

Run with `lean --run GridReplay.lean`. No external files are read.
This is an executable cross-check against GRID_CHECKS in audit_numbers.py.
It does not assert a kernel-checked equality with Routing.run.

A positive integer denotes a word in binary, with leading sentinel 1
and subsequent digits L=0, H=1, in arrival order. A state adds a final
bit for the current direction. Absent entries have zero units, and
integer floors are taken before the successors are combined.
-/

namespace GridReplay

abbrev Table := Std.HashMap Nat Nat
def grid : Nat := 2^112
def cutoff : Nat := grid / 10^16

@[inline] def add (t : Table) (key units : Nat) : Table :=
  if units = 0 then t else t.insert key (t.getD key 0 + units)

/-- One event. The two redraws have the same numerator m, with
2m+1 keys at the current height. -/
def move (m den : Nat) (high : Bool) (src : Table) : Table := Id.run do
  let mut dst : Table := {}
  for (state, q) in src do
    let w := state / 2
    let side := state % 2
    let hi := if side = 1 then 2*w + 1 else w
    let kept := 2*hi + side
    if high then
      dst := add dst kept q
    else
      let lo := if side = 1 then 2*w else w
      let share := q * m / den
      dst := add dst kept (q / den)
      dst := add dst (2*lo) share
      dst := add dst (2*lo+1) share
  return dst

/-- A new table for each incoming word. The initial L is formation. -/
def one (m den w amount : Nat) : Table := Id.run do
  let mut states : Table := {}
  states := add states 2 (amount / 2)
  states := add states 3 (amount / 2)
  states := move m den false states
  let len := w.log2
  for i in [:len] do
    states := move m den (w.testBit (len - 1 - i)) states
  return states

/-- Keep length at most nine for every intermediate layer. The length
eight bound at a reporting layer can be imposed after summing, since
the tested word itself is the sum's key. The unit threshold, in
contrast, is applied before forgetting the direction. -/
def descend (h : Nat) (src : Table) : Table := Id.run do
  let m := 2^h - 1
  let den := 2*m + 1
  let mut dst : Table := {}
  for (w, amount) in src do
    for (s, q) in one m den w amount do
      let v := s / 2
      if v < 2^10 && cutoff ≤ q then
        dst := add dst v q
  return dst

structure Check where
  height : Nat
  digits : Nat
  count : Nat
  deficit : Nat

def checks : List Check := [
  ⟨5, 14, 270, 7665583772318691064917⟩,
  ⟨5, 13, 211, 19332856664213846490325⟩,
  ⟨6, 13, 172, 15870668322334096112750⟩,
  ⟨7, 13, 142, 9598981455230931084015⟩,
  ⟨8, 13, 124, 8993434995845859352777⟩
]

def verify (src : Table) (c : Check) : IO Unit := do
  let threshold := grid / 10^c.digits
  let kept := src.filter fun w q => w < 2^9 && threshold < q
  let mut total := 0
  for (w, q) in kept do
    total := total + q
    if w != 1 && !kept.contains (w / 2) then
      throw (IO.userError s!"Prefix closure failed for code {w} at height {c.height}")
  let data := s!"k={c.height} digits={c.digits} count={kept.size} deficit={grid - total}"
  if kept.size != c.count || total + c.deficit != grid then
    throw (IO.userError s!"Mismatch at {data}. Expected count={c.count} deficit={c.deficit}")
  IO.println s!"{data} OK"

def replay : IO Unit := do
  let mut current := add {} 1 grid
  let mut reports := 0
  for i in [:45] do
    let h := 50 - i
    current := descend h current
    for c in checks do
      if c.height + 1 = h then
        verify current c
        reports := reports + 1
  unless reports = 5 do
    throw (IO.userError s!"Expected five checks, ran {reports}")

end GridReplay

def main : IO Unit := GridReplay.replay
