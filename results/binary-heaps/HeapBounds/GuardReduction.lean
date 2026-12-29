import HeapBounds.DelayUpper

/-!
# Removing the verified rows from the conditional price problem

On selected type-two pairs the first T row always vanishes. So does
the upper U row when the held side receives the first key. These terms
can be dropped both in the joint price and in the fee formula.
-/
namespace HeapBounds.HeldVisit.Posterior
open HeapBounds.Shuffle HeapBounds.Seven HeapBounds.EarlyProgram HeapBounds.MarkedBuild
open HeapBounds.Truncation.Concrete HeapBounds.Truncation.Concrete.Swap
open Encoding Finset
noncomputable section

def residualU (a b : TripleRow) (held : Bool) (f : thirtyOne.S → ℝ) :=
  (Prob.reciprocal 30).combine
    (if held then 0 else diff a.guard b.guard f)
    ((Prob.reciprocal 15).combine (diff a.middle b.middle f) (diff a.low b.low f))

def remaining (z : Staged) (a : Table) (f : thirtyOne.S → ℝ) :=
  let b := planned z
  let c := z.ready.code
  let l := residualU a.left b.left (kind z.ready.first == 2) f
  let r := residualU a.right b.right (kind z.ready.other == 2) f
  (7/15) * diff a.lowT b.lowT f + (15/29) *
    (if c = 18 then residualU a.skip b.skip true f
      else if c < 25 then Prob.half.combine l r else l)

theorem reduceU (a b : TripleRow) (held : Bool) (f : thirtyOne.S → ℝ)
    (s : Related r31.state f f) (upper : held → Agree r31.state a.guard b.guard) :
    a.diff b f = residualU a b held f := by
  cases held
  · rfl
  · have h : diff a.guard b.guard f = 0 := sub_eq_zero.mpr (upper rfl s)
    rw [TripleRow.diff,h]
    rfl

variable {i : Inventory31} (lab : i.labels.Perm (List.range 31)) {σ : Ranks 31}
  {h : Log} {z : Staged} (e : Executes i.make (value σ) h z) (U : Prepared z h)
  (pick : i.picked (value σ))

include lab e pick in
theorem type_two : kind z.held.alt = 2 ∧ kind z.held.win = 2 := by
  obtain ⟨d,l,f,_,marked⟩ := staged_build i (value σ) lab
  have same := (trace_stop e (fun _ => .nil)).symm.trans (trace_stop f (fun _ => .nil))
  obtain ⟨rfl,rfl⟩ := unique_return e f (by rw [same])
  exact (marked pick).symm

include pick in
theorem reduced (f : thirtyOne.S → ℝ) (s : Related r31.state f f) :
    let a := physical lab (U.frame (reach e U stop)) z
    a.diff (planned z) z.ready.code f = remaining z a f := by
  obtain ⟨alt,win⟩ := type_two lab e pick
  let a := physical lab (U.frame (reach e U stop)) z
  let b := planned z
  let c := z.ready.code
  have t := UpperT.zero_diff lab e U alt win f s
  have p (x y : ℝ) : tWeight.combine ((Prob.reciprocal 30).combine 0 x) y =
      7/15*x + 15/29*y := by
    simp only [tWeight,Prob.ratio,Prob.reciprocal,Prob.combine]
    push_cast
    ring
  unfold Table.diff remaining
  dsimp only
  rw [t,p]
  by_cases skip : c = 18
  · rw [ite_eq_left skip,ite_eq_left skip]
    rw [reduceU a.skip b.skip true f s (fun _ => UpperU.skip_agree lab e U alt win skip)]
  rw [ite_eq_right skip,ite_eq_right skip]
  have l : a.left.diff b.left f = residualU a.left b.left (kind z.ready.first == 2) f :=
    reduceU _ _ _ _ s fun h => UpperU.left_agree lab e U alt win skip (eq_of_beq h)
  rw [l]
  by_cases tiny : c < 25
  · have r : a.right.diff b.right f = residualU a.right b.right (kind z.ready.other == 2) f :=
      reduceU _ _ _ _ s fun h => UpperU.right_agree lab e U alt win skip tiny (eq_of_beq h)
    rw [r]
  · rw [ite_eq_right tiny,ite_eq_right tiny]

include pick in
theorem price_remaining (f : thirtyOne.S → ℝ) (s : Related r31.state f f) :
    (actualStep lab (paths 31 (i.make stop) h) (cut_nonempty e)).price f =
      (Boundary.Paid.charged z.ready.code).price f +
        remaining z (physical lab (U.frame (reach e U stop)) z) f := by
  rw [add_comm,← sub_eq_iff_eq_add,discrepancy lab e U,reduced lab e U pick f s]

include pick in
theorem remaining_iff :
    Agree r31.state (actualStep lab (paths 31 (i.make stop) h) (cut_nonempty e))
      (Boundary.Paid.charged z.ready.code) ↔
    ∀ f, Related r31.state f f →
      remaining z (physical lab (U.frame (reach e U stop)) z) f = 0 := by
  rw [Storage.equivalent_iff lab e U]
  exact forall_congr' fun f => forall_congr' fun s => by rw [reduced lab e U pick f s]

include pick in
theorem cost_remaining :
    (actualStep lab (paths 31 (i.make stop) h) (cut_nonempty e)).fee =
      Inventory.Lower.ThirtyOne.fee z.ready.code +
        remaining z (physical lab (U.frame (reach e U stop)) z) (fun _ => 0) := by
  simpa only [Step.price,Dist.const,add_zero,Boundary.Paid.per_code _ (ready_lt z.ready)] using
    price_remaining lab e U pick (fun _ => 0) (fun _ _ _ => rfl)

end
end HeapBounds.HeldVisit.Posterior
#print axioms HeapBounds.HeldVisit.Posterior.remaining_iff
#print axioms HeapBounds.HeldVisit.Posterior.price_remaining
#print axioms HeapBounds.HeldVisit.Posterior.cost_remaining
