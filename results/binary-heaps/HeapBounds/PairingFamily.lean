import HeapBounds.PairingStarts

/-! A family of simultaneous passes. Both the conditional expectation
and the fluctuations are on the original permutation space. -/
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
    (b : ℕ → ℕ) (roots : ℕ → List ℕ)
    (xs : ∀ k, Sample k → List (Row s (b k + 1)))

def Runs : Prop := ∀ᶠ k in atTop, r.Starts (roots k) (xs k)

variable [Fintype s.live.a.Next] [LinearOrder s.live.a.Next]
    (u : s.live.a.Next)

local instance nextSize : Fintype s.next.live.a.S := inferInstanceAs (Fintype s.live.a.Next)
local instance nextOrder : LinearOrder s.next.live.a.S := inferInstanceAs (LinearOrder s.live.a.Next)

def supply (a : Policy s.next) : Rule s.next :=
  ⟨a,r.higher b roots xs u,r.o.up,u,fun _ => true⟩

def update (e : Level.Alphabet s.live.a) (c : r.p.Consistent r.o) (h : r.Runs b roots xs) :
    Stage.Output r.o r.P (r.higher b roots xs u) r.p.q := by
  let _ := marksFinite s e
  apply r.output b roots xs u c
  · filter_upwards [h] with k g σ
    have q := r.before_pass (k:=k) g.exactList.roots (g.exactList.size σ)
    exact ⟨g.ready σ,q.1,q.2.1,q.2.2.1.le.trans g.fits⟩
  · filter_upwards [h] with k g
    exact r.project g.positive g.exactList

def dropRoots (b : ℕ → ℕ) (roots : ℕ → List ℕ) (k : ℕ) := (roots k).drop (2^(b k))

theorem supply_runs (ys : ∀ k, Sample k → List (Row s (b k + 2)))
    (a : Policy s.next) (h : r.Runs (fun k => b k+1) roots ys) :
    (r.supply (fun k => b k+1) roots ys u a).Runs b
      (dropRoots (fun k => b k+1) roots) (r.following (fun k => b k+1) roots ys) := by
  filter_upwards [h] with k g
  refine ⟨g.continue,?_,?_,g.positive⟩
  · intro σ
    have q := r.before_pass (k:=k) g.exactList.roots (g.exactList.size σ)
    exact r.higher_ready (fun k => b k+1) roots ys u (k:=k) (σ:=σ) (q.2.2.1.le.trans g.fits)
  · have t := g.fits
    rw [pow_succ] at t
    omega

end Rule
end
end HeapBounds.Upper.Wake

#print axioms HeapBounds.Upper.Wake.Rule.update
#print axioms HeapBounds.Upper.Wake.Rule.supply_runs
