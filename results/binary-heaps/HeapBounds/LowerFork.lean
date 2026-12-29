import HeapBounds.LowerDeviceVisit

/-! Rules on the physical labels before the last deferred return
is resolved. A pending block carries its independent free key. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation.Concrete
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option Elab.async false


open Forest
namespace Device
variable {n v h p : ℕ} {a : Level n v h p} {m : Device a} {hp : p ≤ v+1} {d : m.Program}
open Layout (Fork)
def up (m : Device a) (hp : p ≤ v+1) : Device (a.next hp) where
  l := {
    K := m.l.Fork
    O := m.Out × m.l.Group
    known := m.l.forkState
    other := fun t => match m.state t.1 with
      | .inl z => .u z (m.l.mark t.2.2)
      | .inr z => .q z (m.l.mark t.2.2)
    rest := m.l.forkOrder
    bare := fun t => .pair (m.order t.1) (m.l.full t.2)
    ksize := by
      rintro (⟨z,b⟩|⟨r,k,b⟩|⟨r,k,b⟩)
      · simp only [Layout.forkOrder,size_pair,Layout.full_size]
        have := m.l.body_size z
        omega
      · simp only [Layout.forkOrder,size_top,size_pair,Layout.full_size]
        have := m.l.ksize k
        omega
      · simp only [Layout.forkOrder,size_top,size_pair]
        have := m.l.ksize k
        have := m.l.body_size b.2
        omega
    osize := by intro t; simp only [size_pair,Layout.full_size,size]; omega
  }
  G := m.l.S × m.l.Group
  shape := fun g => Fork.dir g.1 g.2
  pending := fun g => (m.l.mark g.1,m.l.mark g.2.2)

def direct (m : Device a) (hp : p ≤ v+1) (b g : m.l.Group) : (m.up hp).l.S :=
  .inl (b.1,Fork.dir b.2 g)

def fresh (m : Device a) (hp : p ≤ v+1) (y : m.Out) (g : m.l.Group) : (m.up hp).l.S :=
  .inr (y,g)

theorem mark_fresh (m : Device a) (hp : p ≤ v+1) (y : m.Out) (g : m.l.Group) :
    (m.up hp).l.mark (m.fresh hp y g) = a.returned (m.l.mark g.2) (m.state y) := by
  cases y <;> rfl

def openD (m : Device a) (hp : p ≤ v+1) (d : m.Program) (i : Bool)
    (x s : ℕ) (z : m.l.S) (b : m.l.Group) (u : (m.up hp).l.Raise) (w : (m.up hp).l.Settle) :=
  m.visit d i x s z (fun y => u (Fork.dir y b)) (fun y => w (m.fresh hp y b))

def guard₀ (m : Device a) (hp : p ≤ v+1) (d : m.Program) (i : Bool)
    (x s q : ℕ) (k : m.l.K) (b : m.l.Group) (u : (m.up hp).l.Raise) (w : (m.up hp).l.Settle) :=
  d.fill i x q k (fun z => greater x s (u (Fork.e0 q z b)) (w (.inl (x,Fork.e0 q z b))))
    (fun z => w (m.direct hp (q,z) b))

def guard₁ (m : Device a) (hp : p ≤ v+1) (d : m.Program) (i : Bool)
    (x s q : ℕ) (k : m.l.K) (b : m.l.Group) (u : (m.up hp).l.Raise) (w : (m.up hp).l.Settle) :=
  d.fill i x q k (fun z => greater x b.1
    (greater x s (u (Fork.e1 q z b)) (w (.inl (x,Fork.e1 q z b))))
    (w (m.direct hp b (x,.inl (q,z))))) (fun z => w (m.direct hp b (q,z)))

def openNext (m : Device a) (hp : p ≤ v+1) (d : m.Program) (i : Bool) : (m.up hp).l.Fill :=
  fun x s k u w =>
    match (k : m.l.Fork) with
    | .dir z b => m.openD hp d i x s z b u w
    | .e0 q k b => m.guard₀ hp d i x s q k b u w
    | .e1 q k b => m.guard₁ hp d i x s q k b u w


def ordered (m : Device a) (hp : p ≤ v+1) (d : m.Program) (i : Bool)
    (x r : ℕ) (b g : m.l.Group) (u : (m.up hp).l.Settle) (w : (m.up hp).Out → Prog) :=
  m.visit d i x b.1 b.2
    (fun z => greater x r (u (m.direct hp (b.1,z) g)) (w (.inl (x,m.direct hp (b.1,z) g))))
    (fun z => w (.inl (b.1,m.fresh hp z g)))

def released (m : Device a) (hp : p ≤ v+1) (z : ℕ) (b g : m.l.Group) : (m.up hp).Out :=
  .inr (z,b.1,b.2,g)

def deferred (m : Device a) (hp : p ≤ v+1) (d : m.Program) (x r z s : ℕ)
    (g : m.G) (b : m.l.Group) (u : (m.up hp).l.Settle) (w : (m.up hp).Out → Prog) :=
  d.refill (Level.delayAtQ n) x s g
    (fun j => greater x b.1
      (greater x r (u (m.fresh hp (.inr (z,s,j)) b)) (w (m.released hp z (m.raised x s j) b)))
      (w (m.released hp z b (m.raised x s j))))
    (fun y => greater s b.1 (w (m.released hp z (s,y) b)) (w (m.released hp z b (s,y))))

def build (m : Device a) (hp : p ≤ v+1) (d : m.Program) : (m.up hp).Program where
  fill := m.openNext hp d
  plain := fun i x r t u w =>
    let b : m.l.Group := t.2
    match (t.1 : m.Out) with
    | .inl g => greater g.1 b.1
        (m.ordered hp d i x r g b u w) (m.ordered hp d i x r b g u w)
    | .inr (z,s,j) => m.deferred hp d x r z s j b u w
  refill := fun i x s g u w =>
    m.visit d i x s g.1 (fun z => u (z,g.2)) (fun z => w (m.fresh hp z g.2))

end Device

end
end HeapBounds.Upper
