import HeapBounds.LowerRefill

/-! The untouched free label z passes to the new pending return.
After the fill each child has n labels. Their maxima are fair even
conditional on the resulting internal orders. -/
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

theorem exchange (x z : ℕ) (a b : Forest) :
    Same (insert x (pair (insert z a) b)) (insert z (pair (insert x a) b)) := by
  refine ⟨?_,?_⟩
  · simp only [Forest.insert,Forest.single,keys,List.cons_append,List.nil_append]
    exact List.Perm.swap _ _ _
  · intro v
    simp [Forest.insert,Forest.single,holds,Higher,keys]

variable (q : M.Valid d) (hp : p ≤ v+1) (δ : Bool) (t : Target) (c : Ctx)
    (x r z s : ℕ) (g : M.G) (b : M.l.Group)
    (u : (M.up hp).l.Settle) (w : (M.up hp).Out → Prog) (hr : c.Over r)
include q hr

theorem Valid.deferred_high (f : a.Next → ℝ) (hx : c.Ahead x r)
    (ok : (M.up hp).l.onState t c u f) :
    t.Paid (c.plug (pair (M.loose (z,s,g)) (M.l.full b))) (M.deferred hp d x r z s g b u w)
      ((a.h δ (.q (M.pending g) (M.l.mark b.2))).price f) := by
  let j := (((c.fst (M.l.full b)).snd (single z)).above s)
  have hm : j.Over s := Ctx.over _ _
  have hk : j.Ahead x s := (((hx.over hr).fst _).snd _).ahead _
  rw [deferred]
  apply Target.Paid.change (q.carry (Level.delayAtQ n) t j x s g _ _
    (fun y => f (.inr (.q y (M.l.mark b.2))) + 1 + 1) hm hk ?_)
  · simp only [Level.h,Step.price,Step.map,Dist.map,Dist.const,Dist.add,Step.tests,
      Step.pay,Step.lift]
    push_cast
    ring
  · intro y
    let l := pair (M.loose (z,s,y)) (M.l.full b)
    have e : b.1 ∈ l.keys := List.mem_append_right _ List.mem_cons_self
    have a := hx.yes (t := l) (ok (M.fresh hp (.inr (z,s,y)) b))
    exact (a _).gt ((hx l).1) (c.subset _ e) (fun _ h => ((hx.over hr) l).2 _ h _ e) _

theorem Valid.deferred_low (f : a.Next ⊕ (a.S × a.S) → ℝ) (ok : (M.up hp).onOut t c w f) :
    t.Paid (c.plug (insert x (pair (M.loose (z,s,g)) (M.l.full b))))
      (M.deferred hp d x r z s g b u w)
      ((a.l hp δ (.q (M.pending g) (M.l.mark b.2))).price f) := by
  let j := c.snd (single z)
  let F := fun y => Prob.half.combine
    (f (.inr (y,M.l.mark b.2))) (f (.inr (M.l.mark b.2,y))) + 1
  have eq (y : M.l.S) : (M.l.body y).size = (M.l.body b.2).size :=
    Nat.succ.inj ((M.l.body_size y).trans (M.l.body_size b.2).symm)
  rw [deferred]
  apply Target.Paid.convert _ ((exchange z x (top s (M.l.rest (M.shape g))) (M.l.full b)).lift c)
  apply Target.Paid.change (q.clear (Level.delayAtQ n) t (j.fst (M.l.full b)) x s g _ _ F (1/2) ?_ ?_)
  · simp only [F,Level.l,Step.price,Step.map,Step.lift,Step.pay,Step.mix,Dist.map,
      Dist.mix,Prob.half,Prob.combine,Prob.reciprocal,div_eq_mul_inv,Dist.add,Dist.const,Dist.mul]
    push_cast
    ring
  · intro k
    let y := M.raised x s k
    have a := (hr.snd (single z)).ahead x
    apply Target.Paid.change (Target.fair (c:=j) (x:=x) (y:=b.1) (eq y.2)
      (a.no (t:=.pair (M.l.body y.2) (M.l.full b)) (ok (M.released hp z y b)) _)
      (ok (M.released hp z b y)))
    simp only [F,Prob.half,Prob.combine,Prob.reciprocal]
    change 1/(2:ℕ) * (f (.inr (M.freeMark k,M.l.mark b.2)) + 1) +
      (1-1/(2:ℕ))*f (.inr (M.l.mark b.2,M.freeMark k)) + 1 = _
    push_cast
    ring
  · intro y
    exact Target.fair (c:=j) (x:=s) (y:=b.1) (eq y)
      (ok (M.released hp z (s,y) b)) (ok (M.released hp z b (s,y)))

end Device

end
end HeapBounds.Upper
