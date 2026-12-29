import HeapBounds.NavRate
import HeapBounds.NavWeighted

/-! The potential of a dormant slot is its known parcel charge.
For an active slot the potential after the probe includes the cost
of any flag. The weighted law transfers both charges exactly. -/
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
variable {n v h p : ℕ} {a : Level n v h p} {l : Layout a}

open Inventory Inventory.Pairing

namespace Policy
variable {s : Shelf} (p : Policy s) (d : ℕ)

def cost : Waiting s d → ℝ
  | .inl j => j.2.cost d + j.2.move.out.eval (extraCost s d p.D p.q p.test p.hv p.hc j.1)
  | .inr v => v.cost

def initial (i : Input s d) :=
  Row.cost i.2.2.1 + Row.cost i.2.2.2 + p.rate d i.2

theorem cost_dispatch (i : Input s d) :
    p.cost d (p.dispatch d i) = p.initial d i := by
  rcases i with ⟨r,u,x,y⟩
  cases u <;> cases x <;> cases y <;> try rfl
  all_goals try exact (add_zero _).symm
  · rename_i x y
    change _ + ((_ : Step _ _).out.eval (fun _ => 0)) = _ + (0+0)/2
    simp only [Dist.const,add_zero,zero_div]
    rfl
  · exact congrArg (_ + ·) (Nav.two s.live _ _
      (surcharge s p.D p.q p.test p.hv p.hc d))

theorem pending_weighted :
    (p.pending d).Weighted (p.cost d) (fun y => Row.cost (p.output d y)) := by
  rintro (j|v) t c w f h
  · let g := extraCost s d p.D p.q p.test p.hv p.hc
    let F := fun z : Kind × s.live.a.Next =>
      Layout.corrected s.live.rise.a s.live.rise.e (s.live.k+1) d z.2 + g z.1 z.2
    let G := fun z : Kind × s.live.a.Next => f (some z)
    have e := p.ordinary.ok j t c (fun y => w (.inl y)) (fun z => F z + G z) (by
      intro y
      have u := h (.inl y)
      change t.Paid (c.plug (Row.before (row s d p.D p.q p.test y))) _
        (Row.cost (row s d p.D p.q p.test y) + _) at u
      erw [row_order s d p.D p.q p.test y,row_price s d p.D p.q p.test p.hv p.hc y] at u
      exact u)
    apply e.change
    rw [Dist.add,← add_assoc]
    exact congrArg (· + _) (j.2.assessed d (g j.1))
  · exact h (.inr v)

theorem weighted :
    (p.task d).Weighted (p.initial d) (fun y => Row.cost (p.output d y)) := by
  intro i t c w f h
  rw [← p.cost_dispatch d i]
  exact p.pending_weighted d (p.dispatch d i) t c w f h

#print axioms weighted
end Policy
end Wake
end
end HeapBounds.Upper
