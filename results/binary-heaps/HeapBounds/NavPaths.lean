import HeapBounds.NavShelf
import HeapBounds.SortingPaths

/-! Intermediate outputs of the ordinary upper layers do not depend
on the continuation. This also holds after closing a vacancy. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Truncation.Routing
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest


variable {n v h p : ℕ} {a : Level n v h p} {l : Layout a}
variable (r : Val) (α : Type)

structure Layout.Paths (d : l.Driver) : Prop where
  fill : ∀ x y k (u : (α → Prog) → l.Raise) (w : (α → Prog) → l.Settle),
    Calls r α u → Calls r α w → Path r (fun h => d.fill x y k (u h) (w h))
  plain : ∀ x y k (u : (α → Prog) → l.Settle) (w : (α → Prog) → l.Group → Prog),
    Calls r α u → Calls r α w → Path r (fun h => d.plain x y k (u h) (w h))

theorem Device.Paths.seal {M : Device a} {d : M.Program} (P : M.Paths r α d) :
    M.sealed.Paths r α (M.driver d) := by
  constructor
  · exact P.fill true
  · intro x y k u w up down
    refine P.plain true x y k u (fun z => M.settle d (w z)) up ?_
    rintro (g|g)
    · exact down g
    · exact P.refill true g.1 g.2.1 g.2.2 _ _ (fun _ => down _) (fun _ => down _)

namespace Layout.Paths
variable {r : Val} {α : Type} {d : l.Driver} (P : l.Paths r α d)
include P

theorem visit (x y : ℕ) (k : l.S)
    (u : (α → Prog) → l.Settle) (w : (α → Prog) → l.Group → Prog)
    (up : Calls r α u) (down : Calls r α w) :
    Path r (fun z => l.visit d x y k (u z) (w z)) := by
  rcases k with ⟨s,j⟩|t
  · unfold Layout.visit
    exact P.fill x s j _ _ (fun _ => Path.ask _ _ (up _) (down _)) (fun _ => down _)
  · exact P.plain x y t _ _ up down

theorem ordered (e : IsEmpty a.Pending) (x y : ℕ) (g b : l.Group)
    (u : (α → Prog) → (l.next e).Settle) (w : (α → Prog) → (l.next e).Group → Prog)
    (up : Calls r α u) (down : Calls r α w) :
    Path r (fun z => l.ordered e d x y g b (u z) (w z)) :=
  P.visit x g.1 g.2 _ _ (fun _ => Path.ask _ _ (up _) (down _)) (fun _ => down _)

theorem raise (e : IsEmpty a.Pending) : (l.next e).Paths r α (l.climb e d) := by
  constructor
  · intro x y k u w up down
    change l.Fork at k
    cases k with
    | dir z g => exact P.visit x y z _ _ (fun _ => up _) (fun _ => down _)
    | e0 q j g =>
      exact P.fill x q j _ _ (fun _ => Path.ask _ _ (up _) (down _)) (fun _ => down _)
    | e1 q j g =>
      exact P.fill x q j _ _ (fun _ =>
        Path.ask _ _ (Path.ask _ _ (up _) (down _)) (down _)) (fun _ => down _)
  · intro x y k u w up down
    exact Path.ask _ _
      (P.ordered e x y k.1 k.2 _ _ up down)
      (P.ordered e x y k.2 k.1 _ _ up down)
end Layout.Paths

theorem Layout.Paths.fresh {d : l.Driver} (e : IsEmpty a.Pending)
    (P : l.Paths r (l.next e).Group d) (x : ℕ) (g b : l.Group) :
    Path r (l.fresh e d x g b) :=
  (P.raise e).fill x g.1 (.dir g.2 b) _ _ (fun _ => Path.stop _ _) (fun _ => Path.stop _ _)

theorem Layout.Paths.merge {d : l.Driver} (e : IsEmpty a.Pending)
    (P : l.Paths r (l.next e).Group d) (x : ℕ) (g b : l.Group) :
    Path r (l.merge e d x g b) := Path.ask _ _ (P.fresh r e x g b) (P.fresh r e x b g)

open Realization

theorem paths5 : labels5.Paths r α program5 := (paths r α).seal r α
theorem paths6 : labels6.Paths r α program6 := (paths5 r α).raise e5
theorem paths7 : labels7.Paths r α program7 := (paths6 r α).raise e6
theorem paths8 : labels8.Paths r α program8 := (paths7 r α).raise e7

#print axioms paths8
end
end HeapBounds.Upper
