import HeapBounds.UpperConcrete
import HeapBounds.LowerFinish

/-! The full comparison-tree implementations of terminal completion
return a perfect heap on exactly the original labels. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation.Concrete
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option Elab.async false


open Forest

def target (k n : ℕ) : Target :=
  ⟨n,fun σ t => Perfect k t ∧ t.keys.Perm (List.range n) ∧ t.Heap (value σ)⟩

namespace Layout
variable {n v h p k : ℕ} {a : Level n v h p} {l : Layout a} {d : l.Ender}

def output (d : l.Ender) (g : l.Group) := endState d g.1 g.2 Prog.pure

theorem Closed.output_ok (q : Closed d k) (g : l.Group) :
    (target k n).Paid (l.full g) (output d g) (a.finish (l.mark g.2)) := by
  rw [← add_zero (a.finish _)]
  refine q.state (target k n) (.above .hole g.1) g.1 g.2 _ _ ?_
  intro x u h
  exact Target.Paid.pure (fun σ m lab => ⟨h.perfect,h.perm.trans lab,h.correct _ (mem.mp m)⟩)

end Layout

namespace Realization
set_option pp.maxSteps 2500

def sevenStop : sevenLabels.l.Ender :=
  Device.buildEnd (M:=Base.model) (by decide) Base.driver Base.stop
theorem seven_done : Layout.Closed sevenStop 3 := Base.valid.buildEnd Base.done (by decide)

def fifteenStop : fifteenLabels.l.Ender :=
  Device.buildEnd (M:=sevenLabels) (by decide) sevenCode sevenStop
theorem fifteen_done : Layout.Closed fifteenStop 4 := seven_ok.buildEnd seven_done (by decide)

def thirtyOneStop : thirtyOneLabels.l.Ender :=
  Device.buildEnd (M:=fifteenLabels) (by decide) fifteenCode fifteenStop
theorem thirtyOne_done : Layout.Closed thirtyOneStop 5 := fifteen_ok.buildEnd fifteen_done (by decide)

def unsealedStop : unsealedLabels.l.Ender :=
  Device.buildEnd (M:=thirtyOneLabels) (by decide) thirtyOneCode thirtyOneStop
theorem unsealed_done : Layout.Closed unsealedStop 6 := thirtyOne_ok.buildEnd thirtyOne_done (by decide)

def halt5 : labels5.Ender := Device.sealEnd (M:=unsealedLabels) unsealedStop
theorem done5 : Layout.Closed halt5 6 := Device.sealEnd_ok (M:=unsealedLabels) unsealed_done

def halt6 : labels6.Ender := Layout.raiseEnd e5 halt5
theorem done6 : Layout.Closed halt6 7 := done5.raised _

def halt7 : labels7.Ender := Layout.raiseEnd e6 halt6
theorem done7 : Layout.Closed halt7 8 := done6.raised _

def halt8 : labels8.Ender := Layout.raiseEnd e7 halt7
theorem done8 : Layout.Closed halt8 9 := done7.raised _

theorem price8 (g : labels8.Group) :
    (target 9 511).Paid (labels8.full g) (Layout.output halt8 g)
      (run8.finish (labels8.mark g.2)) := done8.output_ok g

end Realization

#print axioms Realization.price8

end
end HeapBounds.Upper
