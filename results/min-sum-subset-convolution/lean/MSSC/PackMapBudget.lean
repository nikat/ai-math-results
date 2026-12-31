import MSSC.PackCostModels
import MSSC.PackMapRAM

/-! All initial widths of the same packed matrix give the selected
map at that width. The four charges include the outer prefix and
the complete Cartesian power of the repeated letters. -/
namespace MSSC.Edition2.Binary
open Mask RAM.Flow.Butterfly

theorem image_prefix {n t u : Nat} (f : Addr n → Int) (le : u ≤ t) :
    image (w:=n) (t:=u) (matrix f t) = image (w:=n) (t:=u) (matrix f u) := by
  funext a
  rw [image,image,act_image _ _ _ _ le,act_full,Nat.mod_eq_of_lt (offset_lt _)]
  simp only [unravel_offset]

def Cost.Charge {n m t : Nat} (u : Cost n) (v : Cost m) (b : Nat)
    (A : Addr t → Addr (n+m*b)) :=
  2^(n+m*b) * (nonzero (fun i => (u.pair (v.repeated b)).records (A i)) *
    ↑(u.scale*v.scale^b : Nat)) ≤ (2^t-1)*4*(u.score.total*v.score.total^b)

namespace Zone
variable (z w : Zone)

def packed (r b t : Nat) :=
  mixed (w.localM r).score (w.localL r).score (w.localR r).score
    z.i z.j z.l z.D z.U z.V b t z.d

def selected (r b t u : Nat) :=
  image (w:=z.n+r*b) (t:=u) (z.packed w r b t)

theorem charges (r b t u : Nat) (le : u ≤ t) :
    let A := z.selected w r b t u
    A (zeroAddr u) = zeroAddr (z.n+r*b) ∧
    (∀ x y, A (translate x y) = translate (A x) (A y)) ∧
    z.M.Charge (w.localM r) b A ∧ z.L.Charge (w.localL r) b A ∧
    z.R.Charge (w.localR r) b A ∧ z.K.Charge (Cost.constant r) b A := by
  have eq : z.selected w r b t u = z.selected w r b u u := image_prefix _ le
  dsimp only
  rw [eq]
  obtain ⟨a,c,d,e⟩ := mixed_good (w.localM r).score (w.localL r).score (w.localR r).score
    z.i z.j z.l z.D z.U z.V b u z.d
  obtain ⟨zero,lin⟩ := mixed_image (w.localM r).score (w.localL r).score (w.localR r).score
    z.i z.j z.l z.D z.U z.V b u z.d
  exact ⟨zero,lin,z.M.product_bound (w.localM r) b a zero,
    z.L.product_bound (w.localL r) b c zero,z.R.product_bound (w.localR r) b d zero,
    z.K.product_bound (Cost.constant r) b e zero⟩

end Zone
end MSSC.Edition2.Binary
