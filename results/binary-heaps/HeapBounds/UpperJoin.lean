import HeapBounds.UpperVisit

/-! A known upper block has a directed pair or one of two guarded
orientations. Open maxima stay as labels of the physical group even
when they are absent from the abstract state. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation.Concrete
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest
namespace Layout
variable {n v h p : ℕ} {a : Level n v h p} {l : Layout a}

inductive Fork (l : Layout a) where
  | dir (z : l.S) (b : l.Group)
  | e0 (m : ℕ) (k : l.K) (b : l.Group)
  | e1 (m : ℕ) (k : l.K) (b : l.Group)

def forkState (l : Layout a) : l.Fork → a.Directed
  | .dir z b => .d (l.mark z) (l.mark b.2)
  | .e0 _ k b => .e false (l.known k) (l.mark b.2)
  | .e1 _ k b => .e true (l.known k) (l.mark b.2)

def forkOrder (l : Layout a) : l.Fork → Forest
  | .dir z b => .pair (l.body z) (l.full b)
  | .e0 m k b => .top m (.pair (l.rest k) (l.full b))
  | .e1 m k b => .top b.1 (.pair (.top m (l.rest k)) (l.body b.2))

def next (l : Layout a) (e : IsEmpty a.Pending) : Layout (a.upper e) where
  K := l.Fork
  O := l.Group × l.Group
  known := l.forkState
  other := fun t => .u (l.mark t.1.2) (l.mark t.2.2)
  rest := l.forkOrder
  bare := fun t => .pair (l.full t.1) (l.full t.2)
  ksize := by
    rintro (⟨z,b⟩|⟨m,k,b⟩|⟨m,k,b⟩)
    · simp only [forkOrder,size_pair,full_size]
      have := l.body_size z
      omega
    · simp only [forkOrder,size_top,size_pair,full_size]
      have := l.ksize k
      omega
    · simp only [forkOrder,size_top,size_pair]
      have := l.ksize k
      have := l.body_size b.2
      omega
  osize := by intro t; simp only [size_pair,full_size]; omega

def direct (l : Layout a) (e : IsEmpty a.Pending) (a₁ b : l.Group) : (l.next e).S :=
  .inl (a₁.1,Fork.dir a₁.2 b)

def unordered (l : Layout a) (e : IsEmpty a.Pending) (a₁ b : l.Group) : (l.next e).S :=
  .inr (a₁,b)

def openD (l : Layout a) (e : IsEmpty a.Pending) (d : l.Driver)
    (x s : ℕ) (z : l.S) (b : l.Group) (u : (l.next e).Raise) (w : (l.next e).Settle) :=
  l.visit d x s z (fun y => u (Fork.dir y b)) (fun y => w (l.unordered e y b))

def guard₀ (l : Layout a) (e : IsEmpty a.Pending) (d : l.Driver)
    (x s m : ℕ) (k : l.K) (b : l.Group) (u : (l.next e).Raise) (w : (l.next e).Settle) :=
  d.fill x m k (fun z => greater x s (u (Fork.e0 m z b)) (w (.inl (x,Fork.e0 m z b))))
    (fun z => w (l.direct e (m,z) b))

def guard₁ (l : Layout a) (e : IsEmpty a.Pending) (d : l.Driver)
    (x s m : ℕ) (k : l.K) (b : l.Group) (u : (l.next e).Raise) (w : (l.next e).Settle) :=
  d.fill x m k (fun z => greater x b.1
    (greater x s (u (Fork.e1 m z b)) (w (.inl (x,Fork.e1 m z b))))
    (w (l.direct e b (x,.inl (m,z))))) (fun z => w (l.direct e b (m,z)))

def openNext (l : Layout a) (e : IsEmpty a.Pending) (d : l.Driver) : (l.next e).Fill :=
  fun x s k u w =>
    match (k : l.Fork) with
    | .dir z b => l.openD e d x s z b u w
    | .e0 m k b => l.guard₀ e d x s m k b u w
    | .e1 m k b => l.guard₁ e d x s m k b u w

def ordered (l : Layout a) (e : IsEmpty a.Pending) (d : l.Driver) (x r : ℕ)
    (b g : l.Group) (u : (l.next e).Settle) (w : (l.next e).Group → Prog) :=
  l.visit d x b.1 b.2
    (fun z => greater x r (u (l.direct e (b.1,z) g)) (w (x,l.direct e (b.1,z) g)))
    (fun z => w (b.1,l.unordered e z g))

def climb (l : Layout a) (e : IsEmpty a.Pending) (d : l.Driver) : (l.next e).Driver where
  fill := l.openNext e d
  plain := fun x r t u w => greater t.1.1 t.2.1
    (l.ordered e d x r t.1 t.2 u w) (l.ordered e d x r t.2 t.1 u w)

end Layout

end
end HeapBounds.Upper
