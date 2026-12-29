import HeapBounds.PhysicalDescend

/-! Reverse execution of an ordinary nonvacant visit and a final
vacant fill on two sides whose winning direction is known. -/
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Posterior.Exact Truncation.Concrete Encoding Upper Upper.Realization
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false


variable {v : Val} {P : Condition} {k : K} {r x d : ℕ} {a : Heap}

theorem visit (delay : Bool) (core : Core (d+1) a) (go : Revert v (d+1) x a k P) :
    Pull v (fun f => ordinary x delay (d+1) false a (fun e y => k e y f))
      (fun u => sharp u a ∧ P u) := by
  induction d generalizing a k P with
  | zero =>
    cases core with
    | @node d r a b m i j hm =>
      cases i
      cases j
      exact leaf delay _ _ hm go
  | succ d ih =>
    cases core with
    | @node d' r a b m i j hm =>
      let g (w s : Heap) (f : Heap → Prog) :=
        ordinary x delay (d+1) false w (fun e y => again x r w s k e y f)
      let W (w s : Heap) (u : Val) := sharp u w ∧ sibling r w s u ∧ P u
      have e (w s : Heap) (cw : Core (d+1) w) (cs : Core (d+1) s) : Pull v (g w s) (W w s) :=
        ih cw (descend cs rfl go)
      simp only [ordinary]
      exact orient hm g W (e _ _ i j) (e _ _ j i)
        fun _ _ _ ⟨l,⟨h,q,m,n⟩,p⟩ => ⟨⟨l,h,q,m,n⟩,p⟩

def ahead (a b : Heap) (u : Val) :=
  sharp u a ∧ sharp u b ∧ u a.root > u b.root

theorem finish (v : Val) (y : ℕ) (ca : Core 3 a) (b : Heap) :
    Pull v (directed y a b) (ahead a b) := by
  let h : K := fun z t f => match z with
    | .high => f (.node y .D t b)
    | .low => f (.node a.root .U t b)
    | .issue => f (.node a.root .Q t b)
  have step : Revert v 3 y a h (fun u => sharp u b ∧ u a.root > u b.root) := by
    intro e z he
    cases e with
    | high =>
      have eq : z.root = a.root := he.2
      refine done (.node y .D z b) ?_
      rintro u ⟨g,j,t,_,m⟩
      change u z.root > u b.root at m
      rw [eq] at t m
      exact ⟨⟨g,t⟩,j,m⟩
    | low =>
      refine done (.node a.root .U z b) ?_
      rintro u ⟨g,j,t,q,_⟩
      exact ⟨⟨g,t⟩,j,q⟩
    | issue =>
      change 3 = 1 at he
      contradiction
  exact visit true ca step
end
end HeapBounds.HeldVisit.Physical

#print axioms HeapBounds.HeldVisit.Physical.finish
