import MSSC.ExactStage
import MSSC.ProbeCells

/-! Recover the exact modular selector's objective from dense masked
counts. All cells contribute moving reports. Only open cells contribute
genuine hits, with the capacity fixed by the job. -/
namespace MSSC.ExactFilter.Readout
open Joint Covering

variable {n : Nat}

def query (E : ProbeCell.Encode n) (Q : Nat) : Test n :=
  fun L R T => keep Q (E L R T)

variable (r : Roles) (E : ProbeCell.Encode n)

def row (Q : Nat) (x : ProbeCell n) : DenseRow :=
  readRow x.masks r x.cuts x.J (query E Q) x.opened

variable (cells : List (ProbeCell n))

def genuine (G : Nat) : Pool :=
  ⟨G, cells.flatMap (ProbeCell.originals r E)⟩

def moving (i : Nat) : Pool :=
  let xs := cells.flatMap (ProbeCell.extras r E i)
  ⟨xs.length, xs⟩

def future (last : Nat) : List Pool :=
  (List.range last).map fun i => moving r E cells (i+1)

private theorem flat_count (Q : Nat) (events : ProbeCell n → List Select.Event) :
    ((cells.flatMap events).filter (keep Q)).length =
      (cells.map fun x => ((events x).filter (keep Q)).length).sum := by
  induction cells with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, ih,
      List.map_cons, List.sum_cons]

theorem count_reports (Q i : Nat) :
    count Q (moving r E cells i) =
      (cells.map fun x => (x.masks i).reports r x.cuts (query E Q)).sum := by
  rw [count, moving, flat_count]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [ProbeCell.extras, List.filter_map, List.length_map]
  rfl

/-- The report cap can be checked before evaluating any dense sum. -/
theorem count_current (Q : Nat) :
    count Q (moving r E cells 0) =
      (cells.map fun x => (row r E Q x).reported).sum :=
  count_reports r E cells Q 0

variable (last : Nat) (h : ProbeCell.Admissible r cells last)
include h

theorem count_genuine (G Q : Nat) :
    count Q (genuine r E cells G) = openCount cells (row r E Q) := by
  rw [count, genuine, flat_count, openCount]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  have eq := (readRow_exact x.masks r x.cuts x.J (query E Q) x.opened last (h x hx)).genuine_eq
  rw [row, eq]
  cases status : x.opened <;>
    simp only [ProbeCell.originals, status, readRow, ↓reduceIte,
      List.filter_map, List.length_map, trueCount, actual, query] <;> rfl

theorem count_moving (Q i : Nat) (hi : i ≤ last) :
    count Q (moving r E cells i) = movingCount cells (row r E Q) i := by
  rw [count_reports, movingCount]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  exact ((readRow_exact x.masks r x.cuts x.J (query E Q) x.opened last
    (h x hx)).moving_eq i hi).symm

omit h in
private theorem mass_weights (D Q : Nat) (counts : Nat → Nat) (ps : List Pool) (i : Nat)
    (eq : ∀ j (hj : j < ps.length), count Q ps[j] = counts (i+j)) :
    mass D (sieve Q ps) = movingWeights D counts ps i := by
  induction ps generalizing i with
  | nil => rfl
  | cons P ps ih =>
    have head := eq 0 (by simp)
    rw [List.getElem_cons_zero, Nat.add_zero] at head
    have tail : ∀ j (hj : j < ps.length), count Q ps[j] = counts (i+1+j) := by
      intro j hj
      simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 j] using
        eq (j+1) (Nat.succ_lt_succ hj)
    change mass D ({P with events := P.events.filter (keep Q)} :: sieve Q ps) = _
    rw [mass_cons, ih (i+1) tail, movingWeights]
    exact congrArg (fun x => x * (D / den P) + movingWeights D counts ps (i+1)) head

theorem mass_eq (D G Q : Nat) :
    let g := genuine r E cells G
    let P := moving r E cells 0
    let rest := future r E cells last
    mass D (sieve Q (g :: P :: rest)) = denseScore D g P rest cells (row r E Q) := by
  intro g P rest
  have eq (i : Nat) (hi : i < (P :: rest).length) :
      count Q (P :: rest)[i] = movingCount cells (row r E Q) (0+i) := by
    have len : rest.length = last := by simp [rest, future]
    have at_i : (P :: rest)[i] = moving r E cells i := by
      cases i with
      | zero => rfl
      | succ i => simp only [rest, future, List.getElem_cons_succ, List.getElem_map,
          List.getElem_range]
    rw [at_i, Nat.zero_add]
    exact count_moving r E cells last h Q i (by simp [len] at hi; omega)
  change mass D ({g with events := g.events.filter (keep Q)} :: sieve Q (P :: rest)) = _
  rw [mass_cons, mass_weights D Q _ _ 0 eq, denseScore, ← count_genuine r E cells last h G Q]
  rfl

theorem value_eq (D G Q : Nat) :
    let g := genuine r E cells G
    let P := moving r E cells 0
    let rest := future r E cells last
    value Q (flatten D (g :: P :: rest)) = denseScore D g P rest cells (row r E Q) := by
  intro g P rest
  rw [← mass_sieve]
  exact mass_eq r E cells last h D G Q

theorem test_eq (D G A m Q q : Nat) :
    let g := genuine r E cells G
    let P := moving r E cells 0
    let rest := future r E cells last
    test D A m Q g P rest q =
      if m * (cells.map fun x => (row r E (Q*q) x).reported).sum ≤ A * P.cap then
        some (denseScore D g P rest cells (row r E (Q*q)))
      else none := by
  dsimp only
  rw [test, count_current, value_eq r E cells last h D G (Q*q)]

end MSSC.ExactFilter.Readout
