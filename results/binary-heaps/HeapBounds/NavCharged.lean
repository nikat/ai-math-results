import HeapBounds.NavAccounts
import HeapBounds.SortingPrior

/-! The previous rows occur once each. Their potentials plus the
extra charges and the continuation on the raw marks account for
the whole batch. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Truncation.Routing
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest

namespace Wake

open Inventory Inventory.Pairing

namespace Policy
variable {s : Shelf} (p : Policy s) (d : ℕ)

variable (rs : List ℕ) (ys : List (Duo (Row s (d+1)))) (xs : List (Row s (d+1)))
    (h : rs.length = ys.length)
    (g : (ys.map (fun z => z.2.1) ++ ys.map (fun z => z.2.2)).Perm xs)
include h g

theorem inputs :
    ((rs.zip ys).map (p.initial d)).sum = (xs.map Row.cost).sum + (ys.map (p.rate d)).sum := by
  have a := (g.map Row.cost).sum_eq
  rw [List.map_append,List.sum_append,List.map_map,List.map_map] at a
  conv_rhs => rw [← a,← (zip_sides h).2,List.map_map,List.map_map,List.map_map]
  generalize (rs.zip ys) = zs
  induction zs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.map_cons,List.sum_cons,ih,Function.comp_apply]
    unfold initial
    ring

theorem priced (t : Target) (c : Ctx) (w : List (Result s d) → Prog) (f : List (Mark s) → ℝ)
    (hw : ∀ zs, zs.length = ys.length → t.Paid
        (c.plug (pack ((zs.map (p.output d)).map Row.before))) (w zs)
        (((zs.map (p.output d)).map Row.cost).sum + f (zs.map (mark d)))) :
    t.Paid (c.plug (.pair (pack (rs.map single)) (pack (xs.map Row.before))))
      ((p.task d).program (rs.zip ys) w)
      ((xs.map Row.cost).sum + ((ys.map (p.rate d)).sum + ((p.task d).product (rs.zip ys)).eval f)) := by
  rw [← add_assoc,← p.inputs d rs ys xs h g]
  apply Target.Paid.convert _ ((p.prior_perm d rs ys xs h g).lift c)
  apply (p.weighted d).list
  intro zs hz
  rw [List.length_zip,h,min_self] at hz
  have a := hw zs hz
  rw [List.map_map,List.map_map] at a
  exact a

#print axioms priced
end Policy
end Wake
end
end HeapBounds.Upper
