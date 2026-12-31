import MSSC.PackSinglePass
import MSSC.PackPassBridge

/-! Instantiate the reusable stage program with the matrix,
the local letter and the signed data of the current order. -/
namespace MSSC.Edition2.Profile.Fixed.Order
noncomputable section
open MSSC.Edition2.Dense MSSC.Edition2.Dense.Contraction

variable {D : Design} {c digit : ℕ} {F : Fixed D c digit}
    {I : Type} {S : Scope I} {v : I → Order F}
    {B : I → ℕ} {X Y Z : I → Parcel.Feed}

theorem full_cells (v : Order F) : v.full.cellCount = v.cells := by
  rw [← v.full_last]
  exact v.cellCount _

namespace Input
variable (h : Input S v)
include h

theorem worker (hc : 2 ≤ c) (pos : ∀ i, 0 < B i)
    (ok : ∀ i, Evidence.Admissible (v i).profile.n (B i) (X i) (Y i) (Z i)) :
    Pass.Worker S (fun i => (v i).pass (B i) (X i) (Y i) (Z i) (pos i) (ok i))
      (fun i => 3*(v i).profile.passCost digit)
      (fun i => F.dispatchSpace (v i).profile.n + 1) := by
  refine Pass.Worker.of_round (p:=F.base.sheet) (S:=S)
    (w:=fun i => (v i).pass (B i) (X i) (Y i) (Z i) (pos i) (ok i))
    (T:=fun i => 3*(v i).profile.passCost digit)
    (R:=fun i => F.dispatchSpace (v i).profile.n + 1) (fun i j => ((v i).dispatch j).v)
    (fun i => (v i).profile.n) (fun i => (v i).profile.K) (fun i => (v i).cells)
    (fun i => (v i).full_n) (fun i => (v i).full_k) (fun i => (v i).full_cells)
    (fun i j => (v i).full_point j) ?_
  intro U W q ctx j rd step t data unif o l dest base addr reg zero room
  exact (h.grow ctx).complete hc (j:=j) rd step (t:=t) data unif o l
    base addr reg zero room

theorem pattern : Pattern.Input S (fun i => (v i).full) := by
  have eq : (fun i => ((v i).dispatch (Rounds.jMax (v i).profile.n (v i).profile.K)).v)
      = (fun i => (v i).full) := funext fun _ => full_last _
  rw [← eq]
  exact (h.dispatchAt h.jMax).pat

theorem prepare (hc : 2 ≤ c) (b : Reads S B) (p : Poly S.n B) (pos : ∀ i, 0 < B i)
    (x : Parcel.Source S (fun i => (v i).profile.n) X)
    (y : Parcel.Source S (fun i => (v i).profile.n) Y)
    (z : Parcel.Source S (fun i => (v i).profile.n) Z)
    (ok : ∀ i, Evidence.Admissible (v i).profile.n (B i) (X i) (Y i) (Z i)) :
    Pass.Input S (fun i => (v i).pass (B i) (X i) (Y i) (Z i) (pos i) (ok i))
      (fun i => 3*(v i).profile.passCost digit)
      (fun i => F.dispatchSpace (v i).profile.n + 1) := by
  have len : (fun i => (v i).full.n) = (fun i => (v i).profile.n) := funext fun _ => full_n _
  rw [← len] at x y z
  exact ⟨h.pattern,h.J,h.cells.congr (fun i => (v i).full_cells.symm),h.K.congr fun i => (v i).full_k.symm,b,p,x,y,z,
    (F.read_dispatchSpace h.n h.N).add (.const _ 1),
    fun i => (v i).price_cells,h.worker hc pos ok⟩

end Input
end
end MSSC.Edition2.Profile.Fixed.Order
