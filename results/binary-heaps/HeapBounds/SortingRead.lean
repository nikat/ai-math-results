import HeapBounds.SortingPaths
import HeapBounds.SortingMerger
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Truncation.Concrete Truncation.Concrete.Boundary Upper Upper.Realization
open Inventory.Lower.Sorting Inventory.Lower.Sorting.Parents
open scoped Classical
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest


variable (v : Val) (x : ℕ) (u g : l.Group)

theorem fill_path (r : ℕ) (z : l.Fork) : Path v (fill x r z) :=
  (paths v Out63).fill true x r z _ _ (fun _ => Path.stop _ _) (fun _ => Path.stop _ _)

theorem win_path (b : Bool) : Path v (leftWin x b u g) := by
  cases b with
  | false => exact fill_path _ _ _ _
  | true =>
    rcases u with ⟨i,⟨p,k⟩|m⟩
    · rcases g with ⟨j,⟨q,n⟩|s⟩
      · exact Path.ask _ _ (fill_path _ _ _ _) (fill_path _ _ _ _)
      · exact fill_path _ _ _ _
    · exact fill_path _ _ _ _

theorem merge63_path (b : Bool) : Path v (merge63 x b u g) :=
  Path.ask _ _ (win_path _ _ _ _ _) (fill_path _ _ _ _)

def product63 (b : Bool) := (merge63_path v x u g b).output

theorem read63 (b : Bool) (w : Next63) :
    (merge63 x b u g w).cost v = (merge63_path v x u g b).length + (w (product63 v x u g b)).cost v :=
  (merge63_path _ _ _ _ _).cost _

def kernel63 (b : Bool) (u g : l.Group) : Truncation.Concrete.Dist layer5.S :=
  let i := l.mark u.2
  let j := l.mark g.2
  if b then (Join.applyJoin (asPair i j)).out
  else Dist.mix Prob.half ((Join.applyJoin (.inr (i,j))).out) ((Join.applyJoin (.inr (j,i))).out)

def price63 (b : Bool) (u g : l.Group) := Parents.rate joinCharge b (l.mark u.2) (l.mark g.2)

theorem kernel63_eq (b : Bool) (f : layer5.S → ℝ) :
    bill63 b u g f = price63 b u g + (kernel63 b u g).eval f := by
  cases b
  · simp only [bill63,price63,kernel63,Parents.rate,Bool.false_eq_true,ite_false,Dist.mix,
      Prob.half,Prob.reciprocal,Prob.combine,HeldSites.Calendar.Series.visitPrice]
    push_cast
    ring
  · rfl


end
end HeapBounds.HeldVisit.Physical


#print axioms HeapBounds.HeldVisit.Physical.merge63_path
