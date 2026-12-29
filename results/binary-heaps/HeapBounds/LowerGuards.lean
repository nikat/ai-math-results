import HeapBounds.LowerOpen

/-! The directed arm may issue a deferred child. Each guarded
arm restores a directed or guarded state. -/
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
variable (q : M.Valid d) (hp : p ≤ v+1) (δ : Bool) (t : Target) (c : Ctx) (x s : ℕ) (u : (M.up hp).l.Raise)
    (w : (M.up hp).l.Settle) (f : a.Next → ℝ) (hs : c.Over s)
    (ok : (M.up hp).l.onState t c w f)
include q hs ok

theorem Valid.open_dir (z : M.l.S) (b : M.l.Group) :
    t.Paid (c.plug (insert x (M.l.forkOrder (.dir z b)))) (M.openD hp d δ x s z b u w)
      ((a.k δ (M.l.forkState (.dir z b))).price f) := by
  rw [openD,Layout.forkOrder]
  apply Target.Paid.convert _ ((insert_pair x (M.l.body z) (M.l.full b)).symm.lift c)
  apply q.low_visit δ t (c.fst (M.l.full b)) x s z _ _
    (fun y => f (a.returned (M.l.mark b.2) y)) (hs.fst _)
  intro y
  exact (ok (M.fresh hp y b)).change (congrArg f (mark_fresh M hp y b))

theorem Valid.open_e0 (m : ℕ) (k : M.l.K) (b : M.l.Group) :
    t.Paid (c.plug (insert x (M.l.forkOrder (.e0 m k b)))) (M.guard₀ hp d δ x s m k b u w)
      ((a.k δ (M.l.forkState (.e0 m k b))).price f) := by
  have eq : (pair (M.l.rest k) (M.l.full b)).size + 2 = 2*n := by
    rw [size_pair,Layout.full_size]; have := M.l.ksize k; omega
  rw [Layout.forkOrder,Layout.forkState,Level.k,Step.mix_price]
  apply Target.slots eq
  · let j := ((c.above x).above m).fst (M.l.full b)
    have hm : j.Over m := ((c.above x).over m).fst _
    have hx : j.Ahead x m := ((c.over x).ahead m).fst _
    rw [guard₀]
    apply Target.Paid.change (q.upper δ t j x m k _ _
      (fun z => f (.inl (.e false z (M.l.mark b.2))) + 1) hm hx ?_)
    · simp only [Step.price,Dist.add,Dist.const,Step.map,Dist.map,Level.j,Level.bit,Step.tests,
        Step.pay,Step.lift,Bool.false_eq_true,ite_false]
      push_cast
      ring
    · intro z
      exact (hs.ahead x).no (t := M.l.forkOrder (.e0 m z b)) (ok (.inl (x,Fork.e0 m z b))) _
  · rw [guard₀]
    apply Target.Paid.convert _ ((insert_pair x (M.l.rest k) (M.l.full b)).symm.lift (c.above m))
    exact q.lower δ t ((c.above m).fst (M.l.full b)) x m k _ _
      (fun z => f (a.dir z (M.l.mark b.2))) ((c.over m).fst _)
      (fun z => ok (M.direct hp (m,z) b))

theorem Valid.open_e1 (m : ℕ) (k : M.l.K) (b : M.l.Group) :
    t.Paid (c.plug (insert x (M.l.forkOrder (.e1 m k b)))) (M.guard₁ hp d δ x s m k b u w)
      ((a.k δ (M.l.forkState (.e1 m k b))).price f) := by
  have eq : (pair (top m (M.l.rest k)) (M.l.body b.2)).size + 2 = 2*n := by
    rw [size_pair,size_top]; have := M.l.ksize k; have := M.l.body_size b.2; omega
  rw [Layout.forkOrder,Layout.forkState,Level.k,Step.mix_price]
  apply Target.slots eq
  · let j := (((c.above x).above b.1).fst (M.l.body b.2)).above m
    have hm : j.Over m := Ctx.over _ _
    have hx : j.Ahead x m := (((c.over x).above b.1).fst _).ahead _
    rw [guard₁]
    apply Target.Paid.change (q.upper δ t j x m k _ _
      (fun z => f (.inl (.e true z (M.l.mark b.2))) + 1 + 1) hm hx ?_)
    · simp only [Step.price,Dist.add,Dist.const,Step.map,Dist.map,Level.j,Level.bit,Step.tests,
        Step.pay,Step.lift,ite_true]
      push_cast
      ring
    · intro z
      exact ((c.over x).ahead b.1).yes (t := pair (top m (M.l.rest z)) (M.l.body b.2))
        ((hs.ahead x).no (t := M.l.forkOrder (.e1 m z b)) (ok (.inl (x,Fork.e1 m z b))) _) _
  · rw [ite_eq_left rfl,Step.mix_price]
    apply Target.Paid.convert _
      ((insert_pair x (top m (M.l.rest k)) (M.l.body b.2)).symm.lift (c.above b.1))
    let j := (c.above b.1).fst (M.l.body b.2)
    apply Target.slots (c:=j) (M.l.ksize k)
    · rw [guard₁]
      apply Target.Paid.change (q.upper δ t ((j.above x).above m) x m k _ _
        (fun z => f (a.dir (M.l.mark b.2) (.inl z)) + 1) ((j.above x).over m) ((j.over x).ahead m) ?_)
      · simp only [Step.price,Dist.add,Dist.const,Step.map,Dist.map,Step.tests,Step.pay,Step.lift]
        push_cast
        ring
      · intro z
        have hk := (ok (M.direct hp b (x,.inl (m,z)))).convert
          ((comm (M.l.body b.2) (top x (top m (M.l.rest z)))).lift (c.above b.1))
        exact (((c.over b.1).fst (M.l.body b.2)).ahead x).no (t:=top m (M.l.rest z)) hk _
    · rw [guard₁]
      exact q.lower δ t (j.above m) x m k _ _ (fun z => f (a.dir (M.l.mark b.2) z)) (j.over m)
        (fun z => (ok (M.direct hp b (m,z))).convert
          ((comm (M.l.body b.2) (top m (M.l.body z))).lift (c.above b.1)))

end Device

end
end HeapBounds.Upper
