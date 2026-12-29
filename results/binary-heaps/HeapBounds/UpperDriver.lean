import HeapBounds.UpperOrdered

/-! The recursive implementation of every upper operation is sound.
The child visit never receives information from its untouched sibling. -/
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

theorem noneAbove (e : IsEmpty a.Pending) : IsEmpty (a.upper e).Pending :=
  ⟨fun x => Empty.elim x⟩

theorem Sound.raised (q : l.Sound e d) : (l.next e).Sound (noneAbove e) (l.climb e d) := by
  refine ⟨q.next_J,q.next_K,?_,?_⟩
  · intro t c x r z u w f hr hx ok
    change l.Group × l.Group at z
    obtain ⟨b,g⟩ := z
    have he : (l.body b.2).size = (l.body g.2).size :=
      Nat.succ.inj ((l.body_size b.2).trans (l.body_size g.2).symm)
    apply Target.Paid.change
      (Target.fair (x:=b.1) (y:=g.1) (c:=c) he (q.ordered_high t c x r b g u w f hr hx ok)
        (q.ordered_high t c x r g b u w f hr hx ok))
    change _ = (a.h true (.u (l.mark b.2) (l.mark g.2))).price f
    simp only [Level.h,Step.price,Step.mix,Dist.mix,Step.tests,Step.pay,Step.map,
      Dist.map,Prob.combine]
    push_cast
    ring
  · intro t c x r z u w f hr ok
    change l.Group × l.Group at z
    obtain ⟨b,g⟩ := z
    have he : (l.body b.2).size = (l.body g.2).size :=
      Nat.succ.inj ((l.body_size b.2).trans (l.body_size g.2).symm)
    apply Target.Paid.change
      (Target.fair (x:=b.1) (y:=g.1) (c:=c.snd (single x)) he (q.ordered_low t c x r b g u w f hr ok)
        (q.ordered_low t c x r g b u w f hr ok))
    change _ = (Step.mix Prob.half (a.orderedL true (l.mark b.2) (l.mark g.2))
      (a.orderedL true (l.mark g.2) (l.mark b.2))).fee + (1:ℕ) +
        (Step.mix Prob.half (a.orderedL true (l.mark b.2) (l.mark g.2))
          (a.orderedL true (l.mark g.2) (l.mark b.2))).out.eval f
    simp only [Step.price,Nat.cast_one,Step.mix,Dist.mix,Prob.combine]
    ring

end Layout

end
end HeapBounds.Upper
