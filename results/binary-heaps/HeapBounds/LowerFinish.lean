import HeapBounds.UpperFinish
import HeapBounds.LowerBoundary

/-! Resolving a pending child before finishing its pair. The formula
charges the refill and then the price of its actual output state. -/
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
open Layout
variable {n v h p k : ℕ} {a : Level n v h p} {M : Device a} {d : M.Program}
    {f : M.l.Ender}

def endTwo (d : M.Program) (f : M.l.Ender) (r : ℕ) (z : M.Out × M.l.Group)
    (w : Tree → Prog) : Prog :=
  match z.1 with
  | .inl b => endBoth f r b z.2 w
  | .inr g => M.close d (Level.delayAtQ n) g (fun b => endBoth f r b z.2 w)

def buildEnd (hp : p ≤ v+1) (d : M.Program) (f : M.l.Ender) : (M.up hp).l.Ender where
  ordered := endFork f
  other := endTwo d f

theorem Valid.buildEnd (q : M.Valid d) (h : Closed f k) (hp : p ≤ v+1) :
    Closed (buildEnd hp d f) (k+1) := by
  refine ⟨h.fork,?_⟩
  intro t c r z w α ok
  change M.Out × M.l.Group at z
  rcases z with ⟨b|g,i⟩
  · exact h.both t c r b i w α ok
  · let y := fun b => endBoth f r b i w
    let β := a.finish (M.l.mark i.2) + α
    have yes : M.l.onGroup t (c.fst (M.l.full i)) y (fun z => a.finish z + β) := by
      intro b
      exact (h.both t c r b i w α ok).change (add_assoc _ _ _)
    apply (q.closing (Level.delayAtQ n) t _ g _ _ yes).change
    rw [high_add]
    exact (add_assoc _ _ _).symm

def sealEnd (f : M.l.Ender) : M.sealed.Ender where
  ordered := f.ordered
  other := f.other

theorem sealEnd_ok (h : Closed f k) : Closed (sealEnd (M:=M) f) k :=
  ⟨h.ordered,h.other⟩

end Device

namespace Base

def tree (r p j : ℕ) : Tree := .node r (.node p .nil .nil) (.node j .nil .nil)

def stop : model.l.Ender where
  ordered := fun r s j w => w (tree r s j)
  other := fun r z w => w (tree r z.1 z.2)

theorem done : Layout.Closed stop 2 := by
  constructor
  · intro t c r s j w α ok
    have key : Done 2 r (tree r s j) (top s (single j)) :=
      ((Done.leaf s).dir (Done.leaf j) r).strengthen (.refl _)
        (fun _ e => ⟨e.1,trivial,e.2⟩)
    apply (ok _ _ key).change
    exact (zero_add α).symm
  · intro t c r z w α ok
    apply (ok _ _ ((Done.leaf z.1).pair (Done.leaf z.2) r)).change
    exact (zero_add α).symm

end Base

end
end HeapBounds.Upper
