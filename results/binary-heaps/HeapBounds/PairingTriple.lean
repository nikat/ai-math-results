import HeapBounds.PairingFamily
import HeapBounds.NavTriple

/-! The remaining comparison cost at any perfect height is the
sum of three normalized expectations on that same sample space. -/
namespace HeapBounds.Upper.Wake
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Forest
open Inventory Inventory.Lower Inventory.Lower.Sorting Inventory.Pairing Policy
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option Elab.async false
set_option pp.maxSteps 3000

variable {s : Shelf} {k d : ℕ} {rs : List ℕ}

open Filter
namespace Rule
variable [Fintype s.live.a.S] [LinearOrder s.live.a.S] (r : Rule s)

def amount (d k : ℕ) := Inventory.avg (r.p.delta d r.o r.P k)

variable [Fintype s.next.live.a.S] [LinearOrder s.next.live.a.S]
    [Fintype s.next.next.live.a.S] [LinearOrder s.next.next.live.a.S]
    (t : Rule s.next) (u : Rule s.next.next)
    (b : ℕ → ℕ) (roots : ℕ → List ℕ)
    (xs : ∀ k, Sample k → List (Row s (b k + 3)))

theorem total_price
    (e : Level.Alphabet s.live.a) (e' : Level.Alphabet s.next.live.a)
    (e'' : Level.Alphabet s.next.next.live.a)
    (c : r.p.Consistent r.o) (c' : t.p.Consistent t.o) (c'' : u.p.Consistent u.o)
    (a : r.Runs (fun k => b k+2) roots xs)
    (a' : t.Runs (fun k => b k+1) (dropRoots (fun k => b k+2) roots)
      (r.following (fun k => b k+2) roots xs))
    (a'' : u.Runs b (dropRoots (fun k => b k+1) (dropRoots (fun k => b k+2) roots))
      (t.following (fun k => b k+1) (dropRoots (fun k => b k+2) roots)
        (r.following (fun k => b k+2) roots xs))) :
    ∀ᶠ k in atTop, Inventory.avg (fun σ =>
      triple r t u (b k) k (roots k) ((xs k σ).map Row.token)) / (2:ℝ)^k =
      r.amount (b k+2) k + (t.amount (b k+1) k + u.amount (b k) k) := by
  filter_upwards [a,a',a''] with k h g j
  unfold triple
  rw [h.value e c]
  refine congrArg (r.amount (b k+2) k + ·) ?_
  refine (g.value e' c' (fun zs => u.price (b k) k
    (((roots k).drop (2^(b k+2))).drop (2^(b k+1))) zs (fun _ => 0))).trans ?_
  refine congrArg (t.amount (b k+1) k + ·) ?_
  refine (j.value e'' c'' (fun _ => 0)).trans ?_
  rw [avg_const,zero_div,add_zero]
  rfl

end Rule
end
end HeapBounds.Upper.Wake

#print axioms HeapBounds.Upper.Wake.Rule.total_price
