import MSSC.PackActualTarget

/-! The unshifted interpretation of a full cell index. These masks
depend on the order and quotas alone. All batches use this same
representation, including in numeric tests and in the correction. -/
namespace MSSC.Edition2.Dense.Pattern
open Block Masks Kron Covering.Quota Combinations

variable {m d r : Nat} {p : Sheet m d r} (v : Pattern p)

abbrev cutCount := ways (v.X+v.Y) v.X * p.cuts^v.b
abbrev Place := Fin v.cellCount
abbrev Part := Fin v.cutCount

def front (c : v.Place) : v.Front := Cell.get (leftFin (leftFin c))
def blocks (c : v.Place) : p.Tests v.b := Little.digits (rightFin (leftFin c))
def unionMask (c : v.Place) := unrank v.D (v.X+v.Y) (rightFin c).val
def localCuts (u : v.Part) : p.Cuts v.b := Little.digits (rightFin u)
def U (c : v.Place) (u : v.Part) := pick v.D (v.unionMask c) v.X (leftFin u).val
def V (c : v.Place) (u : v.Part) := v.unionMask c ^^^ v.U c u

def A (c : v.Place) (u : v.Part) :=
  v.first (v.front c).I (v.U c u) (p.source 0 (v.blocks c) (v.localCuts u))

def B (c : v.Place) (u : v.Part) :=
  v.second (v.front c).J (v.V c u) (p.partner (v.blocks c) (v.localCuts u))

def T (c : v.Place) :=
  v.third (v.front c).I (v.front c).J (v.unionMask c) (v.blocks c)

theorem union_lt (c : v.Place) : v.unionMask c < 2^v.D := unrank_lt (rightFin c).isLt
theorem union_count (c : v.Place) : ones v.D (v.unionMask c) = v.X+v.Y :=
  unrank_ones (rightFin c).isLt

theorem fits (c : v.Place) (u : v.Part) : Fits v.D (v.unionMask c) v.X (v.U c u) :=
  pick_fits (by rw [union_count];exact (leftFin u).isLt)

theorem partition (c : v.Place) (u : v.Part) :
    Suffix.Union v.D (v.U c u) (v.V c u) (v.unionMask c) ∧
    Fits v.D (v.unionMask c) v.Y (v.V c u) := by
  have h := (v.fits c u).split (v.union_lt c)
  rwa [v.union_count,Nat.add_sub_cancel_left] at h

theorem A_lt (c : v.Place) (u : v.Part) : v.A c u < 2^v.n := first_lt ..
theorem B_lt (c : v.Place) (u : v.Part) : v.B c u < 2^v.n := second_lt ..
theorem T_lt (c : v.Place) : v.T c < 2^v.n := third_lt ..

end MSSC.Edition2.Dense.Pattern
