import HeapBounds.NavDispatch
import HeapBounds.SortingPacking

/-! The precondition of a pass is exactly the input forest
reordered by the schedule and the fresh root names. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Truncation.Routing
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option Elab.async false

open Forest Inventory Inventory.Pairing

namespace Wake


namespace Policy

theorem zip_sides {α β : Type} {xs : List α} {ys : List β} (h : xs.length = ys.length) :
    (xs.zip ys).map Prod.fst = xs ∧ (xs.zip ys).map Prod.snd = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨a,b⟩ := ih (ys:=ys) (Nat.succ.inj h)
      simp [a,b]

variable {s : Shelf} (p : Policy s) (d : ℕ) (rs : List ℕ)
    (ys : List (Duo (Row s (d+1)))) (xs : List (Row s (d+1)))

theorem prior_zip (h : rs.length = ys.length) :
    Same ((p.task d).prior (rs.zip ys))
      (.pair (pack (rs.map single))
        (pack (ys.map fun z => pair (Row.before z.2.1) (Row.before z.2.2)))) := by
  let a := fun z : Duo (Row s (d+1)) => pair (Row.before z.2.1) (Row.before z.2.2)

  have eq : (p.task d).before = fun t => pair (single t.1) (a t.2) := by
    funext t
    exact p.before d t.1 t.2
  rw [Task.prior,eq]
  have u := pack_zip (single ∘ Prod.fst) (a ∘ Prod.snd) (rs.zip ys)
  rw [← List.map_map,← List.map_map, (zip_sides h).1,(zip_sides h).2] at u
  exact u

theorem prior_perm
    (h : rs.length = ys.length)
    (g : (ys.map (fun z => z.2.1) ++ ys.map (fun z => z.2.2)).Perm xs) :
    Same ((p.task d).prior (rs.zip ys))
      (.pair (pack (rs.map single)) (pack (xs.map Row.before))) := by
  have a := g.map Row.before
  rw [List.map_append,List.map_map,List.map_map] at a
  exact (p.prior_zip d rs ys h).trans ((Same.refl _).together
    ((pack_zip _ _ ys).trans ((pack_append _ _).symm.trans (pack_perm a))))

variable {α : Type} [Fintype α] [LinearOrder α] {k : ℕ} {t : Sample k}
    {P : Plan α} {tag : Row s (d+1) → Tag α} {test : α → Bool}

theorem regroup (ready : P.Ready k t tag test xs)
    (he : Even xs.length) (len : rs.length = (P.arrange k tag test xs).length) :
    Same ((p.task d).prior (rs.zip (P.arrange k tag test xs)))
      (.pair (pack (rs.map single)) (pack (xs.map Row.before))) :=
  p.prior_perm d rs _ xs len (Plan.Ready.permutation ready he)

end Policy

end Wake
end
end HeapBounds.Upper

#print axioms HeapBounds.Upper.Wake.Policy.regroup
