import MSSC.PackSingleWorker
import MSSC.PackPassOutput

/-! A complete order. Its increment is nonnegative at every output
mask. Positivity characterizes a genuine tight cut of positive
weight, even when several cells contribute at one mask. -/
namespace MSSC.Edition2.Profile.Fixed
noncomputable section
open MSSC.Edition2.Dense MSSC.Edition2.Dense.Contraction

variable {D : Design} {c digit : ℕ}

theorem single (F : Fixed D c digit) (hc : 2 ≤ c) : F.Single := by
  intro I S v order l X Y Z x y z b read cap pos good dest _ _ _ _ room
  let w := fun i => (v i).pass (b i) (X i) (Y i) (Z i) (pos i) (good i)
  let P := fun i => (v i).profile.passCost digit
  let R := fun i => F.dispatchSpace (v i).profile.n+1
  have input : Pass.Input S w (fun i => 3*P i) R :=
    order.prepare (X:=X) (Y:=Y) (Z:=Z) hc read cap pos x y z good
  exact Pass.output (C:=fun i => F.reserve (v i).profile.n) (p:=F.base.sheet) (w:=w) (S:=S) (dest:=dest)
    (P:=P) (R:=R) (n:=fun i => (v i).profile.n) input l (fun i => (v i).full_n) room
    (fun i => (v i).full) X Y Z (fun i => (v i).space_cells hc)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

end
end MSSC.Edition2.Profile.Fixed
#print axioms MSSC.Edition2.Profile.Fixed.single
