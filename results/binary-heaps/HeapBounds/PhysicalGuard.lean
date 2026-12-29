import HeapBounds.PhysicalVisit

/-! Recovering a guarded skeleton after the open side has been
filled, including the case where the old runner-up wins the test. -/
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Posterior.Exact Truncation.Concrete Encoding Upper Upper.Realization
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false


def oldGuard (x : ℕ) (c : Bool) (w a b : Heap) (u : Val) :=
  sharp u a ∧ sharp u b ∧ u x > u w.root ∧ u x > u b.root ∧ u w.root > u a.root ∧
    (if c then u b.root > u w.root else u w.root > u b.root)

def guardTail (x y : ℕ) (c : Bool) (b : Heap) : K :=
  fun result z k =>
    if result = .high then
      let keep := k (.node y (if c then .E1 else .E0) (z.set x) b)
      let put := k (.node x (if c then .E1 else .E0) z b)
      let test := greater y x keep put
      if c then greater b.root y (k (.node x .D b z)) test else test
    else if c then k (.node x .D b z) else k (.node x .D z b)

def recover (x y : ℕ) (c : Bool) (w a b : Heap) : K :=
  fun e z k => match e with
    | .high => ascent y x true .D z a (fun i t => guardTail x y c b i t k)
    | .low => guardTail x y c b .low (.node w.root .U z a) k
    | .issue => guardTail x y c b .low (.node w.root .Q z a) k

variable {v : Val} {x y : ℕ} {w a b z : Heap}

theorem retain (c : Bool) (hz : z.root = w.root) :
    Pull v (recover x y c w a b .high z) (fun u => back w y .high z u ∧ oldGuard x c w a b u) := by
  cases c
  · apply branch
    · refine done (.node y .E0 (.node x .D z a) b) ?_
      rintro u ⟨⟨g,i,p,_,q⟩,j,t,_,m,n⟩
      change u z.root > u a.root at q
      change u z.root > u b.root at n
      rw [hz] at p q n
      exact ⟨⟨⟨g,lt_trans p t⟩,i,j,p,m,q,n⟩,t⟩
    · refine done (.node x .E0 (.node y .D z a) b) ?_
      rintro u ⟨⟨g,i,p,_,q⟩,j,t,l,_,n⟩
      change u z.root > u a.root at q
      change u z.root > u b.root at n
      rw [hz] at p q n
      exact ⟨⟨⟨g,p⟩,i,j,lt_trans p t,l,q,n⟩,t⟩
  · apply branch
    · refine done (.node x .D b (.node y .D z a)) ?_
      rintro u ⟨j,⟨g,i,p,_,q⟩,t,l,n⟩
      change u z.root > u a.root at q
      rw [hz] at p q
      exact ⟨⟨⟨g,p⟩,i,j,lt_trans p l,t,q,lt_trans p n⟩,n⟩
    · apply branch
      · refine done (.node y .E1 (.node x .D z a) b) ?_
        rintro u ⟨⟨g,i,p,_,q⟩,j,t,l,m,n⟩
        change u z.root > u a.root at q
        change u b.root > u z.root at n
        rw [hz] at p q n
        exact ⟨⟨⟨⟨g,lt_trans p t⟩,i,j,p,m,q,n⟩,l⟩,t⟩
      · refine done (.node x .E1 (.node y .D z a) b) ?_
        rintro u ⟨⟨g,i,p,_,q⟩,j,t,l,m,n⟩
        change u z.root > u a.root at q
        change u b.root > u z.root at n
        rw [hz] at p q n
        exact ⟨⟨⟨⟨g,p⟩,i,j,lt_trans p t,l,q,n⟩,m⟩,t⟩

theorem guarded (v : Val) (x y : ℕ) (c : Bool) (core : Core 2 w) (a b : Heap) :
    Pull v (guardFill y c (.node x .D w a) b) (fun u => sharp u w ∧ oldGuard x c w a b u) := by
  have run : Revert v 2 y w (recover x y c w a b) (oldGuard x c w a b) := by
    intro e z hz
    cases e with
    | high => exact retain c hz.2
    | low =>
      cases c
      · refine done (.node x .D (.node w.root .U z a) b) ?_
        rintro u ⟨⟨g,i,p,q,_⟩,j,t,l,n⟩
        exact ⟨⟨g,p⟩,i,j,t,l,q,n⟩
      · refine done (.node x .D b (.node w.root .U z a)) ?_
        rintro u ⟨j,⟨g,i,p,q,_⟩,t,l,n⟩
        exact ⟨⟨g,p⟩,i,j,l,t,q,n⟩
    | issue =>
      change 2 = 1 at hz
      contradiction
  exact visit true core run

end
end HeapBounds.HeldVisit.Physical

#print axioms HeapBounds.HeldVisit.Physical.guarded
