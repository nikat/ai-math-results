import HeapBounds.LowerPending

/-! All six operations are preserved by growth to the next
level, with the delayed rule selected at the original edge height. -/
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

theorem Valid.step (q : M.Valid d) (hp : p ≤ v+1) : (M.up hp).Valid (M.build hp d) := by
  refine ⟨q.next_J hp,?_,?_,?_,q.shift hp,q.refilled hp⟩
  · intro δ t c x s j u w f hs ok
    change M.l.Fork at j
    cases j with
    | dir z b => exact q.open_dir hp δ t c x s u w f hs ok z b
    | e0 m k b => exact q.open_e0 hp δ t c x s u w f hs ok m k b
    | e1 m k b => exact q.open_e1 hp δ t c x s u w f hs ok m k b
  · intro δ t c x r z u w f hr hx ok
    change M.Out × M.l.Group at z
    rcases z with ⟨b|⟨y,s,k⟩,g⟩
    · have he : (M.l.body b.2).size = (M.l.body g.2).size :=
        Nat.succ.inj ((M.l.body_size b.2).trans (M.l.body_size g.2).symm)
      apply Target.Paid.change
        (Target.fair (x:=b.1) (y:=g.1) (c:=c) he
          (q.ordered_high hp δ t c x r b g u w f hr hx ok)
          (q.ordered_high hp δ t c x r g b u w f hr hx ok))
      change _ = (a.h δ (.u (M.l.mark b.2) (M.l.mark g.2))).price f
      simp only [Level.h,Step.price,Step.mix,Dist.mix,Step.tests,Step.pay,Step.map,
        Dist.map,Prob.combine]
      push_cast
      ring
    · exact q.deferred_high hp δ t c x r y s k g u w hr f hx ok
  · intro δ t c x r z u w f hr ok
    change M.Out × M.l.Group at z
    rcases z with ⟨b|⟨y,s,k⟩,g⟩
    · have he : (M.l.body b.2).size = (M.l.body g.2).size :=
        Nat.succ.inj ((M.l.body_size b.2).trans (M.l.body_size g.2).symm)
      let F (z : a.Next) := f (.inl z)
      have ku : (M.up hp).l.onGroup t c (fun t => w (.inl t)) F :=
        fun y => ok (.inl y)
      apply Target.Paid.change
        (Target.fair (x:=b.1) (y:=g.1) (c:=c.snd (single x)) he
          (q.ordered_low hp δ t c x r b g u w F hr ku)
          (q.ordered_low hp δ t c x r g b u w F hr ku))
      change _ = (Step.mix Prob.half (a.orderedL δ (M.l.mark b.2) (M.l.mark g.2))
        (a.orderedL δ (M.l.mark g.2) (M.l.mark b.2))).fee + (1:ℕ) +
        (Step.mix Prob.half (a.orderedL δ (M.l.mark b.2) (M.l.mark g.2))
          (a.orderedL δ (M.l.mark g.2) (M.l.mark b.2))).out.eval F
      simp only [Step.price,Nat.cast_one,Step.mix,Dist.mix,Prob.combine]
      ring
    · exact q.deferred_low hp δ t c x r y s k g u w hr f ok

end Device

end
end HeapBounds.Upper
