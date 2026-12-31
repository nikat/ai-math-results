import MSSC.PackTrialPoint

/-! Exact value of the array update for one batch. Multiplicity is
the full number of matching addresses, including repeated masks,
with exactly one hit per matching numerical word. -/
namespace MSSC.Edition2.Dense.Trial
open Block Parcel Contraction FloorFilter FloorFilter.Packed Kron

variable {m d r : Nat} {p : Sheet m d r} (t : Trial) (o : Output) (l : Leg)
    (w : Parcel p) (j : Nat)

def batch :=
  total w.nTargets fun i => t.amount w.v o l (w.target i).index j

theorem one_target (z : Target w) :
    (total (4^t.cs.length) fun k =>
      Pack.accum (Target.instances w)
        (((t.back w.v.n).query o z k).contribution (volume t.cs)
          (t.first w.v.n) (t.second w.v.n) l j)) =
    t.amount w.v o l z.index j := by
  simp only [Target.globalSum]
  rw [total_flip]
  apply total_congr
  intro a
  rw [total_flip]
  exact total_congr fun u => t.offset_total o l z a u j

theorem batch_eq :
    ((t.back w.v.n).queries o w).result (t.first w.v.n) (t.second w.v.n)
      (bits t.cs) l j = t.batch o l w j := by
  let f := fun i : Fin (w.nTargets*4^t.cs.length) =>
    Pack.accum (Target.instances w)
      (((t.back w.v.n).query o (w.target (leftFin i)) (@rightFin w.nTargets (4^t.cs.length) i)).contribution
        (volume t.cs) (t.first w.v.n) (t.second w.v.n) l j)
  change total (w.nTargets*4^t.cs.length) f = _
  rw [total_pair]
  apply total_congr
  intro i
  rw [← t.one_target o l w j (w.target i)]
  apply total_congr
  intro k
  simp only [f,leftFin_pairFin,rightFin_pairFin]

end MSSC.Edition2.Dense.Trial
