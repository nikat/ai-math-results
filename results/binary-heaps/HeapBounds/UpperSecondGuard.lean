import HeapBounds.UpperFirstGuard

/-! In the second guard orientation the vacant call may stop
between the two maxima. The middle branch reverses the physical
children to leave the known winner first. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation.Concrete
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest
namespace Layout
variable {n v h p : ℕ} {a : Level n v h p} {l : Layout a}
variable {e : IsEmpty a.Pending} {d : l.Driver}

theorem Sound.open_e1 (q : l.Sound e d) (t : Target) (c : Ctx) (x s : ℕ)
    (u : (l.next e).Raise) (w : (l.next e).Settle) (f : a.Next → ℝ) (hs : c.Over s)
    (ok : (l.next e).onState t c w f) (m : ℕ) (k : l.K) (b : l.Group) :
    t.Paid (c.plug (insert x (l.forkOrder (.e1 m k b)))) (l.guard₁ e d x s m k b u w)
      ((a.k true (l.forkState (.e1 m k b))).price f) := by
  have eq : (pair (top m (l.rest k)) (l.body b.2)).size + 2 = 2*n := by
    rw [size_pair,size_top]; have := l.ksize k; have := l.body_size b.2; omega
  rw [forkOrder,forkState,Level.k,Step.mix_price]
  apply Target.slots eq
  · let j := (((c.above x).above b.1).fst (l.body b.2)).above m
    have hm : j.Over m := Ctx.over _ _
    have hx : j.Ahead x m := (((c.over x).above b.1).fst _).ahead _
    rw [guard₁]
    apply Target.Paid.change (q.upper t j x m k _ _
      (fun z => f (.inl (.e true z (l.mark b.2))) + 1 + 1) hm hx ?_)
    · simp only [Step.price,Dist.add,Dist.const,Step.map,Dist.map,Level.j,Level.bit,Step.tests,
        Step.pay,Step.lift,ite_true]
      push_cast
      ring
    · intro z
      exact ((c.over x).ahead b.1).yes (t := pair (top m (l.rest z)) (l.body b.2))
        ((hs.ahead x).no (t := l.forkOrder (.e1 m z b)) (ok (.inl (x,Fork.e1 m z b))) _) _
  · rw [ite_eq_left rfl,Step.mix_price]
    apply Target.Paid.convert _
      ((insert_pair x (top m (l.rest k)) (l.body b.2)).symm.lift (c.above b.1))
    let j := (c.above b.1).fst (l.body b.2)
    apply Target.slots (c:=j) (l.ksize k)
    · rw [guard₁]
      apply Target.Paid.change (q.upper t ((j.above x).above m) x m k _ _
        (fun z => f (a.dir (l.mark b.2) (.inl z)) + 1) ((j.above x).over m) ((j.over x).ahead m) ?_)
      · simp only [Step.price,Dist.add,Dist.const,Step.map,Dist.map,Step.tests,Step.pay,Step.lift]
        push_cast
        ring
      · intro z
        have hk := (ok (l.direct e b (x,.inl (m,z)))).convert
          ((comm (l.body b.2) (top x (top m (l.rest z)))).lift (c.above b.1))
        exact (((c.over b.1).fst (l.body b.2)).ahead x).no (t:=top m (l.rest z)) hk _
    · rw [guard₁]
      exact q.lower t (j.above m) x m k _ _ (fun z => f (a.dir (l.mark b.2) z)) (j.over m)
        (fun z => (ok (l.direct e b (m,z))).convert
          ((comm (l.body b.2) (top m (l.body z))).lift (c.above b.1)))

theorem Sound.next_K (q : l.Sound e d) : (l.next e).KLaw (l.climb e d).fill := by
  intro t c x s j u w f hs ok
  change l.Fork at j
  cases j with
  | dir z b => exact q.open_dir t c x s u w f hs ok z b
  | e0 m k b => exact q.open_e0 t c x s u w f hs ok m k b
  | e1 m k b => exact q.open_e1 t c x s u w f hs ok m k b

end Layout

end
end HeapBounds.Upper
