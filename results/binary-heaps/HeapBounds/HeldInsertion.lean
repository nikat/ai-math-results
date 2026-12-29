import HeapBounds.HeldField

/-!
# The three outcomes after sorting the winning triple

Each leaf gives a new seven-key state with exactly the inequalities
recorded by its marks. This retains the entire thirty-one-key draw
needed to fill the second vacant root.
-/
namespace HeapBounds.HeldVisit.Posterior
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.EarlyProgram HeapBounds.MarkedBuild Finset
open HeapBounds.Truncation.Concrete
open scoped Classical
noncomputable section
namespace Exact
open HeapBounds.OrdinaryFifteen (down7 put7)
open Encoding
open Boundary (u d)
open HeapBounds.Truncation.Concrete.Swap

namespace Insert

def up (x : ℕ) (a c : Triple) (m : ℕ) : Block :=
  ⟨x,⟨a.root,a.first,a.other,true⟩,c,true,m⟩

def mid (x : ℕ) (a c : Triple) (m : ℕ) : Block :=
  ⟨a.root,⟨x,a.first,a.other,true⟩,c,false,m⟩

def down (x : ℕ) (a c : Triple) (m : ℕ) : Block :=
  ⟨a.root,⟨a.first,x,a.other,false⟩,c,false,m⟩

variable {s : Sample} {x y r : ℕ} {b : Block} {z : Ready} {a c : Triple}

theorem windows (d : Inner s x y r b z a c true) (ha : a.known) (m : ℕ) :
    Window (high s x a.root) y ⟨r,up x a c (m+1),b,false⟩ ∧
    Window (high (low s x a.root) x a.first) y ⟨r,mid x a c (m+1),b,false⟩ ∧
    Window (low (low s x a.root) x a.first) y ⟨r,down x a c m,b,false⟩ := by
  have t := Field.project d ((local6 _ _ _).free x)
  have p : x ∈ x :: (a.keys ++ c.keys) := List.mem_cons_self
  have i : a.root ∈ x :: (a.keys ++ c.keys) := List.mem_cons_of_mem _ List.mem_cons_self
  have j : a.first ∈ x :: (a.keys ++ c.keys) := List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self)
  have ni : x ≠ a.root := fun e =>
    (List.nodup_cons.mp t.unique).1 (e ▸ List.mem_cons_self)
  have nj : x ≠ a.first := fun e =>
    (List.nodup_cons.mp t.unique).1 (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  have below := Field.lose d p i ni
  refine ⟨Field.window (z:=z) ?_,Field.window (z:=z) ?_,Field.window (z:=z) ?_⟩
  · apply (Field.win d p i).shift .rfl
    intro v
    rw [l7_iff]
    simp only [up,L6,L3,L2,ha,true_implies]
    exact ⟨fun h => ⟨h.2,lt_trans h.1.2 h.2,h.1⟩,fun h => ⟨h.2.2,h.1⟩⟩
  · apply (Field.win below p j).shift (List.Perm.swap _ _ _)
    intro v
    rw [l7_iff]
    simp [mid,L6,L3,L2,ha,Higher]
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨_,_⟩,l⟩,u⟩,q⟩,h⟩,n⟩
      exact ⟨h,q,⟨⟨n,lt_trans l n⟩,l⟩,u⟩
    · rintro ⟨h,q,⟨⟨n,_⟩,l⟩,u⟩
      exact ⟨⟨⟨⟨⟨⟨lt_trans n h,lt_trans l (lt_trans n h)⟩,l⟩,u⟩,q⟩,h⟩,n⟩
  · apply (Field.lose below p j nj).shift
      ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _))
    intro v
    rw [l7_iff]
    simp [down,L6,L3,L2,ha,Higher]
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨h,_⟩,l⟩,u⟩,q⟩,_⟩,n⟩
      exact ⟨h,q,⟨n,l⟩,u⟩
    · rintro ⟨h,q,⟨n,l⟩,u⟩
      exact ⟨⟨⟨⟨⟨⟨h,lt_trans l h⟩,l⟩,u⟩,q⟩,lt_trans n h⟩,n⟩

end Insert
end Exact
end
end HeapBounds.HeldVisit.Posterior
#print axioms HeapBounds.HeldVisit.Posterior.Exact.Insert.windows
