import HeapBounds.HeldLower

/-!
# Joint price law for a selected held pair

The selected 2/2 merge has the charged fee on every reachable
transcript. Its output distribution agrees with the canonical
kernel on every test invariant under swapping unresolved children.
-/
namespace HeapBounds.HeldVisit.Posterior
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.EarlyProgram HeapBounds.MarkedBuild Finset
open HeapBounds.Truncation.Concrete
open scoped Classical
noncomputable section
namespace Exact
open HeapBounds.OrdinaryFifteen (down7 put7)
open Encoding
open Boundary (u d)
open HeapBounds.Truncation.Concrete.Swap

variable {i : Inventory31} {t : Staged} {h : Log} {σ : Ranks 31}
    (lab : i.labels.Perm (List.range 31)) (e : Executes i.make (value σ) h t)
    (a : Prepared t h)

theorem lower_agree (hw : kind t.held.win = 2) (hb : kind t.held.alt = 2) :
    Agree r31.state (physical lab (a.frame (reach e a stop)) t).lowT (planned t).lowT := by
  intro f g related
  let D := a.frame (reach e a stop)
  have ne : (low (onT D) D.x D.t).Nonempty :=
    (nonempty_split (both D).1 (by decide) (guardT_count D)).2
  change (observed lab (low (onT D) D.x D.t) (bound_t t)).price f = _
  rw [observed_price lab ne]
  have paid := (Insert.formed (t:=t) (start e a) hw hb f).changePrice
    (Insert.ledger (state15 t.ready) f).symm
  refine Eq.trans (average lab e a (q:=Insert.execute t) ne ?_ paid ?_)
    (Insert.tab_access (Storage.code_on_cut e) related)
  · exact fun _ ht => ((onT_mem D _).mp (mem_filter.mp ht).1).1
  · intro τ ht k
    have lo : ¬value τ t.ready.root > value τ t.held.win.root :=
      ((onT_mem D τ).mp (mem_filter.mp ht).1).2
    rw [ordinaryOrder,Staged.ordinary,greater_run,ite_eq_right lo]
    rfl

include a in
theorem selected (pick : i.picked (value σ)) :
    Agree r31.state (actualStep lab (paths 31 (i.make stop) h) (cut_nonempty e))
      (Boundary.Paid.charged t.ready.code) := by
  obtain ⟨hb,hw⟩ := type_two lab e pick
  intro f g related
  have fg : f = g := funext fun x => related (Storage.refl31 x)
  subst g
  rw [reconstructed lab a e,← planned_eq t,Table.price,Table.price,
    partner_agree lab e a hw hb f related,Table.t,Table.t,Step.mix_price,Step.mix_price,
    UpperT.agree lab e a hb hw related,lower_agree lab e a hw hb related]

include a in
theorem selected_fee (pick : i.picked (value σ)) :
    (actualStep lab (paths 31 (i.make stop) h) (cut_nonempty e)).fee =
      Inventory.Lower.ThirtyOne.fee t.ready.code := by
  have h : Related r31.state (fun _ => 0) (fun _ => 0) := fun _ _ _ => rfl
  simpa only [Step.price,Dist.const,add_zero,Boundary.Paid.per_code _ (ready_lt t.ready)] using
    selected lab e a pick h

include a in
theorem selected_output (pick : i.picked (value σ)) (f : Price) (q : Related r31.state f f) :
    (actualStep lab (paths 31 (i.make stop) h) (cut_nonempty e)).out.eval f =
      (Boundary.Paid.charged t.ready.code).out.eval f := by
  have m := selected lab e a pick q
  rw [Step.price,Step.price,selected_fee lab e a pick,
      Boundary.Paid.per_code _ (ready_lt t.ready)] at m
  exact add_left_cancel m
end Exact
end
end HeapBounds.HeldVisit.Posterior
#print axioms HeapBounds.HeldVisit.Posterior.Exact.lower_agree
#print axioms HeapBounds.HeldVisit.Posterior.Exact.selected
#print axioms HeapBounds.HeldVisit.Posterior.Exact.selected_fee
#print axioms HeapBounds.HeldVisit.Posterior.Exact.selected_output
