import HeapBounds.SortingPath
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation.Concrete
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 12000
set_option Elab.async false


namespace Device
variable {n v c p : ℕ} {a : Level n v c p} {m : Device a} {b : m.Program}
variable {r : Val} {α : Type} (h : m.Paths r α b)
include h
theorem Paths.visit (i : Bool) (x y : ℕ) (k : m.l.S)
    (u : (α → Prog) → m.l.Settle) (w : (α → Prog) → m.Out → Prog)
    (up : Calls r α u) (down : Calls r α w) :
    Path r (fun z => m.visit b i x y k (u z) (w z)) := by
  rcases k with ⟨p,j⟩|t
  · unfold Device.visit
    exact h.fill i x p j _ _ (fun _ => Path.ask _ _ (up _) (down _)) (fun _ => down _)
  · exact h.plain i x y t _ _ up down

theorem Paths.ordered (hp : p ≤ v+1) (i : Bool) (x y : ℕ) (g d : m.l.Group)
    (u : (α → Prog) → (m.up hp).l.Settle) (w : (α → Prog) → (m.up hp).Out → Prog)
    (up : Calls r α u) (down : Calls r α w) :
    Path r (fun z => m.ordered hp b i x y g d (u z) (w z)) :=
  h.visit i x g.1 g.2 _ _ (fun _ => Path.ask _ _ (up _) (down _)) (fun _ => down _)

theorem Paths.raise (hp : p ≤ v+1) : (m.up hp).Paths r α (m.build hp b) := by
  constructor
  · intro i x y k u w up down
    change m.l.Fork at k
    cases k with
    | dir z g =>
      exact h.visit i x y z _ _ (fun _ => up _) (fun _ => down _)
    | e0 q j g =>
      exact h.fill i x q j _ _ (fun _ => Path.ask _ _ (up _) (down _)) (fun _ => down _)
    | e1 q j g =>
      exact h.fill i x q j _ _ (fun _ =>
        Path.ask _ _ (Path.ask _ _ (up _) (down _)) (down _)) (fun _ => down _)
  · intro i x y k u w up down
    change m.Out × m.l.Group at k
    rcases k with ⟨g|⟨z,s,j⟩,d⟩
    · exact Path.ask _ _
        (h.ordered hp i x y g d _ _ up down)
        (h.ordered hp i x y d g _ _ up down)
    · exact h.refill _ x s j _ _ (fun _ =>
        Path.ask _ _ (Path.ask _ _ (up _) (down _)) (down _)) (fun _ => Path.ask _ _ (down _) (down _))
  · intro i x y g u w up down
    exact h.visit i x y g.1 _ _ (fun _ => up _) (fun _ => down _)

end Device

namespace Realization
theorem paths (r : Val) (α : Type) : unsealedLabels.Paths r α unsealedCode :=
  ((((Base.paths r α).raise (by decide)).raise (by decide)).raise (by decide)).raise (by decide)
end Realization
end
end HeapBounds.Upper

#print axioms HeapBounds.Upper.Realization.paths
