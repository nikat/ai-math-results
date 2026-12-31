import MSSC.PackFrontProgram

/-! Enumerate all cells of a batch by a Cartesian product of its
compacted prefix, local cells and an ordinary suffix union. Their
global destinations are independent of the chosen address width. -/
namespace MSSC.Edition2.Dense
open Block Masks Kron Covering.Quota Combinations

variable {m d r : Nat} {p : Sheet m d r} {w : Parcel p}

abbrev Pattern.unionCount (v : Pattern p) := ways v.D (v.X+v.Y)
abbrev Pattern.localCount (v : Pattern p) := p.cells^v.b
abbrev Pattern.cellCount (v : Pattern p) :=
  Cell.count v.z.n v.z.i v.z.j * v.localCount * v.unionCount

def Target.index (z : Target w) : Fin w.v.cellCount :=
  pairFin (pairFin z.front.index (Little.code z.localCells))
    ⟨rank w.v.D (w.v.X+w.v.Y) z.s,rank_lt z.cap z.weight⟩

namespace Parcel
variable (w : Parcel p)

abbrev nTargets := w.kept.length*w.v.localCount*w.v.unionCount
abbrev Key := Fin w.nTargets

def prefixAt (i : w.Key) := leftFin (leftFin i)
def blockAt (i : w.Key) := rightFin (leftFin i)
def unionAt (i : w.Key) := rightFin i

def target (i : w.Key) : Target w :=
  let u := w.prefixAt i
  ⟨w.cell u,w.cell_eq u,w.localLine u,w.cell_row u,Little.digits (w.blockAt i),
    unrank w.v.D (w.v.X+w.v.Y) (w.unionAt i).val,
    unrank_lt (w.unionAt i).isLt,unrank_ones (w.unionAt i).isLt⟩

theorem target_index (i : w.Key) :
    (w.target i).index = pairFin (pairFin (w.cell (w.prefixAt i)).index (w.blockAt i))
      (w.unionAt i) := by
  apply pairFin_inj.mpr
  refine ⟨pairFin_inj.mpr ⟨rfl,Little.code_digits _⟩,Fin.ext (rank_unrank (w.unionAt i).isLt)⟩

theorem target_inj {i j : w.Key} (h : (w.target i).index = (w.target j).index) : i=j := by
  rw [target_index,target_index] at h
  obtain ⟨a,b⟩ := pairFin_inj.mp h
  obtain ⟨c,d⟩ := pairFin_inj.mp a
  apply split_ext (split_ext _ d) b
  apply w.cell_inj
  change w.cell (w.prefixAt i) = w.cell (w.prefixAt j)
  rw [← Cell.get_index (w.cell (w.prefixAt i)),c,Cell.get_index]

theorem target_all (z : Target w) : ∃ i : w.Key, w.target i = z := by
  have ins : w.q.batch w.u (w.q.row z.front.code) = w.start := by
    rw [← z.here]
    exact w.q.batch_id _ _ z.row.isLt
  obtain ⟨a,ok⟩ := w.complete z.front z.same ins
  let b := Little.code z.localCells
  let c : Fin w.v.unionCount := ⟨_,rank_lt z.cap z.weight⟩
  refine ⟨pairFin (pairFin a b) c,?_⟩
  have e : w.localLine a = z.row := by
    have hh := w.cell_row a
    rw [ok,← z.here] at hh
    apply Fin.ext
    exact (w.q.local_id w.u w.start (w.localLine a).isLt).symm.trans
      ((congrArg (w.q.localRow w.u) hh).trans (w.q.local_id w.u w.start z.row.isLt))
  simp only [target,prefixAt,blockAt,unionAt,leftFin_pairFin,rightFin_pairFin,b,c,
    Little.digits_code,unrank_rank z.cap z.weight,ok,e]

end Parcel
end MSSC.Edition2.Dense
