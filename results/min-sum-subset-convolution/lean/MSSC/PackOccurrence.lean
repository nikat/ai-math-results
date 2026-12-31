import MSSC.PackQueryTotals

/-! Address-labelled occurrences on the global cells. Neither the
row batch nor the numerical trial belongs to a cell's identity. -/
namespace MSSC.Edition2.Dense
open Block Masks Kron Parcel

variable {m d r : Nat} {p : Sheet m d r} {w : Parcel p}

namespace Pattern
variable (v : Pattern p)

abbrev Address := Fin (2^v.t)

def donor (c : v.Place) (a : v.Address) (u : v.Part) :=
  v.first (v.physical (v.front c) a.val) (v.U c u)
    (p.source (v.localCode a.val) (v.blocks c) (v.localCuts u))

def active (c : v.Place) (a : v.Address) :=
  ones v.z.n (v.physical (v.front c) a.val) = v.z.i ∧
  p.accepts (v.localCode a.val) (v.blocks c)

instance (c : v.Place) (a : v.Address) : Decidable (v.active c a) := by
  unfold active Sheet.accepts
  infer_instance

theorem donor_lt (c : v.Place) (a : v.Address) (u : v.Part) : v.donor c a u < 2^v.n :=
  first_lt ..

end Pattern

namespace Target
variable (z : Target w)

theorem globalFront : w.v.front z.index = z.front := by
  simp only [Pattern.front,index,leftFin_pairFin,Cell.get_index]

theorem globalBlocks : w.v.blocks z.index = z.localCells := by
  simp only [Pattern.blocks,index,leftFin_pairFin,rightFin_pairFin,Little.digits_code]

theorem globalUnion : w.v.unionMask z.index = z.s := by
  simp only [Pattern.unionMask,index,rightFin_pairFin,Combinations.unrank_rank z.cap z.weight]

theorem globalT : w.v.T z.index = z.T := by
  rw [Pattern.T,z.globalFront,z.same,z.globalUnion,z.globalBlocks]
  rfl

def occurrence (a : w.v.Address) (u : w.v.Part) : Occ w := (a,leftFin u,rightFin u)

theorem globalA (a : w.v.Address) (u : w.v.Part) :
    w.v.donor z.index a u = z.A (occurrence a u) := by
  rw [Pattern.donor,z.globalFront,Pattern.U,z.globalUnion,z.globalBlocks]
  rfl

theorem globalB (a : w.v.Address) (u : w.v.Part) :
    w.v.B z.index u = z.B (occurrence a u) := by
  rw [Pattern.B,z.globalFront,z.same,Pattern.V,Pattern.U,z.globalUnion,z.globalBlocks]
  rfl

theorem globalValid (a : w.v.Address) (u : w.v.Part) :
    w.v.active z.index a ↔ z.Valid (occurrence a u) := by
  rw [Pattern.active,z.globalFront,z.globalBlocks]
  rfl

theorem globalSum (f : Occ w → Int) :
    Pack.accum (instances w) f =
      total (2^w.v.t) fun a => total w.v.cutCount fun u => f (occurrence a u) := by
  rw [instances,Pack.accum_product _ _ (fun i j => f (i,j))]
  apply total_congr
  intro a
  rw [total_pair,Pack.accum_product _ _ (fun i j => f (a,i,j))]
  simp only [occurrence,leftFin_pairFin,rightFin_pairFin]
  rfl

end Target
end MSSC.Edition2.Dense
