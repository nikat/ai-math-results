import HeapBounds.PhysicalLabels

/-! Place the local physical outputs on the matched input positions. -/
namespace HeapBounds.Upper.Forest
def pack (ts : List Forest) := ts.foldr Forest.pair .empty

theorem pack_keys (ts : List Forest) : (pack ts).keys = ts.flatMap keys := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact congrArg (t.keys ++ ·) ih

theorem pack_holds (ts : List Forest) (v : EarlyProgram.Val) :
    (pack ts).holds v ↔ ∀ t ∈ ts, t.holds v := by
  induction ts with
  | nil => simp [pack,holds]
  | cons t ts ih =>
    change t.holds v ∧ (pack ts).holds v ↔ _
    rw [ih,List.forall_mem_cons]
end HeapBounds.Upper.Forest

namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Posterior.Exact Truncation.Concrete Encoding Upper Upper.Realization
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false


open HeldSites HeldSites.Calendar HeldSites.Calendar.Matching Inventory
variable {k : ℕ}

theorem valid_at (p : Slot k) (d : Bool) (s : Sample k) : Valid (value (p.ranks s)) 4 (p.output d s) := by
  cases d
  · exact (Twin31.run inputs _).valid
  · exact (actualRun local_labels _).valid

theorem perm_at (p : Slot k) (d : Bool) (s : Sample k) :
    (p.output d s).keys.Perm (List.range 31) := by
  cases d
  · exact (Twin31.run inputs _).perm
  · exact (actualRun local_labels _).perm

def chosen (s : Sample k) (i : Top k) : Slot k × Bool :=
  (sheet (feasible (enough (i:=expand i) i.isLt) s)).atIndex i

theorem chosen_eq (s : Sample k) (i : Top k) : physical.atSlot k (expand i) s = some (chosen s i) := by
  change Matching.read k (expand i) s = _
  rw [Matching.read,dite_eq_left (show (expand i).val < 2^k/32 from i.isLt)]
  rfl

def row (s : Sample k) (i : Top k) : l.Group :=
  let p := (chosen s i).1
  group (labelMap (p.site s)) (p.output (chosen s i).2 s)

theorem row_mark (s : Sample k) (i : Top k) :
    l.mark (row s i).2 = physical.rawAt k s (expand i) := by
  unfold row Series.rawAt Series.markAt realizedAt
  rw [chosen_eq]
  exact group_mark _ (valid_at _ _ _)

def residual (k : ℕ) := (List.range (2^k/32-1)).map Forest.single

def rows (s : Sample k) := (List.ofFn (fun i => l.full (row s i)))

def frontier (s : Sample k) := Forest.pack (residual k ++ rows s)

end
end HeapBounds.HeldVisit.Physical

#print axioms HeapBounds.HeldVisit.Physical.row_mark
