import HeapBounds.LowerOrdered

/-! Vacant filling of a deferred pair charges an extra amount exactly
when the inserted label occupies the highest slot. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation.Concrete
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option Elab.async false


open Forest
namespace Device
variable {n v h p : ℕ} {a : Level n v h p} {M : Device a} {d : M.Program}
open Layout (Fork)

variable (q : M.Valid d) (hp : p ≤ v+1) (δ : Bool) (t : Target) (c : Ctx)
    (x s : ℕ) (g : (M.up hp).G) (u : (M.up hp).G → Prog) (w : (M.up hp).l.Settle)
include q

theorem Valid.shift (f : (a.next hp).Pending → ℝ) (hs : c.Over s) (hx : c.Ahead x s)
    (ok : ∀ z, t.Paid (c.plug ((M.up hp).l.rest ((M.up hp).shape z)))
      (u z) (f ((M.up hp).pending z))) :
    t.Paid (c.plug ((M.up hp).l.rest ((M.up hp).shape g)))
      ((M.build hp d).refill δ x s g u w)
      (((a.next hp).pendingH δ ((M.up hp).pending g)).price f - 1) := by
  change M.l.S × M.l.Group at g
  obtain ⟨z,b⟩ := g
  apply Target.Paid.change (q.high_visit δ t (c.fst (M.l.full b)) x s z
    (fun k => u (k,b)) (fun y => w (M.fresh hp y b))
    (fun k => f (k,M.l.mark b.2)) (hs.fst _) (hx.fst _) (fun k => ok (k,b)))
  change _ = (a.pendingHigh δ (M.l.mark z,M.l.mark b.2)).price f - 1
  simp only [Level.pendingHigh,Step.price,Step.lift,Step.map,Step.tests,Step.pay,Dist.map]
  push_cast
  ring

theorem Valid.refilled (f : (a.next hp).S → ℝ) (extra : ℝ)
    (hu : ∀ z, t.Paid (c.plug ((M.up hp).l.full ((M.up hp).raised x s z)))
      (u z) (f ((M.up hp).freeMark z) + extra))
    (hw : ∀ z, t.Paid (c.plug ((M.up hp).l.full (s,z))) (w z) (f ((M.up hp).l.mark z))) :
    t.Paid (c.plug (insert x (top s ((M.up hp).l.rest ((M.up hp).shape g)))))
      ((M.build hp d).refill δ x s g u w)
      (((a.next hp).clear δ ((M.up hp).pending g)).price f + (Prob.reciprocal (2*n+1)).val * extra) := by
  change M.l.S × M.l.Group at g
  obtain ⟨z,b⟩ := g
  have eq : (pair (M.l.body z) (M.l.full b)).size + 2 = 2*n+1 := by
    rw [size_pair,Layout.full_size]; have := M.l.body_size z; omega
  let g₁ := fun k => f (a.dir k (M.l.mark b.2))
  let g₂ := fun k => f (a.returned (M.l.mark b.2) k)
  let p := M.visit d δ x s z (fun k => u (k,b)) (fun y => w (M.fresh hp y b))
  have up : t.Paid (c.plug (top x (top s (.pair (M.l.body z) (M.l.full b))))) p
      ((a.high δ (M.l.mark z)).price g₁ + extra) := by
    rw [← Layout.high_add]
    exact q.high_visit δ t (((c.above x).above s).fst (M.l.full b)) x s z _ _
      (fun k => g₁ k + extra) (((c.above x).over s).fst _) (((c.over x).ahead _).fst _)
      (fun k => hu (k,b))
  have dn : t.Paid (c.plug (top s (insert x (.pair (M.l.body z) (M.l.full b))))) p
      ((a.low δ (M.l.mark z)).price g₂) := by
    apply Target.Paid.convert _ ((insert_pair x (M.l.body z) (M.l.full b)).symm.lift (c.above s))
    exact q.low_visit δ t ((c.above s).fst (M.l.full b)) x s z _ _ g₂ ((c.over _).fst _)
      (fun y => (hw (M.fresh hp y b)).change (congrArg f (mark_fresh M hp y b)))
  apply (Target.slots eq up dn).change
  change _ = (a.refill δ (M.l.mark z,M.l.mark b.2)).price f + _
  simp only [Level.refill,Step.price,Step.mix,Step.map,Dist.map,Dist.mix,g₁,g₂,Prob.combine]
  ring

end Device

end
end HeapBounds.Upper
