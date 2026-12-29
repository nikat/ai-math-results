import ClockSpectra.Decision

/-! Finite inventory of residual tables at production cap three. -/
namespace ClockSpectra.Decision.Cap3
open Profile Pump

def blocks : Nat → List W
  | 0 => [[]]
  | n+1 => (Prune.letters 3).flatMap fun i => (blocks n).map (i :: ·)
def words := blocks 1 ++ blocks 2 ++ blocks 3

def shortlist (P : Rules) : Bool :=
  (Prune.positiveTerm P == Prune.negativeTerms P) &&
  ((Prune.letters 3).any fun i => (P i).length > 2) &&
  ((Prune.letters 3).any fun i => (P i).length = 2) &&
  ((Prune.letters 3).all fun i => (P i) != [i,i]) &&
  !connected P &&
  (Prune.letters 3).all (fun i => Prune.entry P i i ≤ 2) &&
  !Prune.parityTest P

def earlier (P : Rules) : Bool :=
  (closedPair.run P).isNone && (singleton.run P).isNone &&
  (trace.renamed.run P).isNone && (mixed.renamed.run P).isNone &&
  (extra.renamed.run P).isNone

def representatives : List Triple := [
  ([0, 0, 1], [1, 2], [2]),
  ([0, 0, 1], [2, 1], [2]),
  ([0, 0, 1], [2, 2], [1]),
  ([0, 0, 2], [1, 2], [1]),
  ([0, 0, 2], [2, 1], [1]),
  ([0, 0, 2], [2, 2], [1]),
  ([0, 1, 0], [1, 2], [2]),
  ([0, 1, 0], [2, 1], [2]),
  ([0, 1, 0], [2, 2], [1]),
  ([0, 1, 2], [0, 1], [2]),
  ([0, 1, 2], [1, 0], [2]),
  ([0, 2, 0], [0, 0], [2]),
  ([0, 2, 0], [0, 2], [2]),
  ([0, 2, 0], [1, 2], [1]),
  ([0, 2, 0], [2, 0], [2]),
  ([0, 2, 0], [2, 1], [1]),
  ([0, 2, 0], [2, 2], [1]),
  ([1, 0, 0], [1, 2], [2]),
  ([1, 0, 0], [2, 1], [2]),
  ([1, 0, 0], [2, 2], [1]),
  ([1, 0, 2], [0, 1], [2]),
  ([1, 0, 2], [1, 0], [2]),
  ([1, 1, 2], [0, 0], [2]),
  ([2, 0, 0], [1, 2], [1]),
  ([2, 0, 0], [2, 1], [1]),
  ([2, 0, 0], [2, 2], [1]),
  ([2, 0, 1], [0, 1], [2]),
  ([2, 0, 1], [1, 0], [2]),
  ([2, 1, 0], [0, 1], [2]),
  ([2, 1, 0], [1, 0], [2]),
  ([2, 1, 1], [0, 0], [2])]

def listed (P : Rules) := decide (raw P ∈ representatives)

def check (P : Rules) : Bool :=
  !shortlist P || (Prune.removeOne P).isSome || !earlier P || listed P
def row (a : W) := (blocks 2).all fun b => words.all fun c => check (table (a,b,c))

end ClockSpectra.Decision.Cap3
