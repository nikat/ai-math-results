import HeapBounds.Siblings

/-!
# Projecting a selected pair to the preceding level

The three laws are the unknown pair, the same pair after revealing
its orientation, and the ordered pair left by a high visit.
-/
namespace HeapBounds.Truncation.Concrete
open Guard Guard.Mark TermCheck.PrefixData.Reflect
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
namespace Level
variable {n v c p : ℕ} (a : Level n v c p) (ne : IsEmpty a.Pending)

def highSide (d : Dist a.Next) (fallback : a.Directed) :=
  (d.bind (fun z => ((a.joined ne).run true z).out)).map (Boundary.asKnown (a.upper ne) fallback)

structure Project (d : Dist a.Next) (f : Price) : Prop where
  joint : Apart ((a.joined ne).totalPrice d) (fun w => cost n w U f f)
  oriented : ∀ z, Apart (a.directedPrice ne (a.oriented d z))
    (fun w => cost n w (D false) f f)
  high : ∀ z, Apart (a.directedPrice ne (a.highSide ne d z))
    (fun w => cost n w (D false) (fun u => f (.H::u)) f)

theorem project (hn : 1 < n) (x y : Dist a.S) {f : Price}
    (h : Apart (a.G ne (Dist.mix Prob.half x y)) f) :
    a.Project ne (a.joint x y) f := by
  constructor
  · rw [a.joint_mean ne hn]
    exact Apart.price hn U h h
  · intro z
    rw [a.oriented_price ne hn]
    exact Apart.price hn (D false) h h
  · intro z
    erw [highSide,a.high_restore ne,a.high_price ne hn]
    exact Apart.price hn (D false) (((a.machine ne).forget _ .H).trans (h.pre .H)) h

theorem project_left (hn : 1 < n) {d : Dist a.S} {f : Price}
    (h : Apart (a.G ne d) f) : a.Project ne (a.leftPool ne d) (tune n .fair f) :=
  a.project ne hn ((a.machine ne).following d .L) d ((a.machine ne).paid_low d h n)

theorem project_open (hn : 1 < n) {d : Dist a.S} {f : Price} {nonD : a.S → Bool}
    (h : Apart (a.G ne d) f) (h₁ : (a.machine ne).Highest d n nonD) :
    a.Project ne (a.continuing ne d nonD) (tune n .vacant f) :=
  a.project ne hn (((a.machine ne).following d .L).given nonD) d
    ((a.machine ne).paid_part hn h₁ h)

theorem project_right (hn : 1 < n) {d : Dist a.S} {f : Price}
    (h : Apart (a.G ne d) f) :
    Apart (a.directedPrice ne (a.rightPool d))
      (fun w => cost n w (D false) (fun u => f (.H::u)) f) := by
  rw [a.right_price ne hn]
  exact Apart.price hn (D false) (((a.machine ne).forget _ .H).trans (h.pre .H)) h
end Level
end
end HeapBounds.Truncation.Concrete

#print axioms HeapBounds.Truncation.Concrete.Level.project_open
#print axioms HeapBounds.Truncation.Concrete.Level.project_left
