import HeapBounds.UpperChoice

/-! Deferred visits need two extra operations. The pending object
records the direction under a free root. A fill reports its top slot
through a separate continuation, allowing a surcharge only there. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation.Concrete
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option Elab.async false


open Forest
variable {n v h p : ℕ} {a : Level n v h p}

structure Device (a : Level n v h p) where
  l : Layout a
  G : Type
  shape : G → l.K
  pending : G → a.Pending

namespace Device
variable (b : Device a)

abbrev Issue := ℕ × ℕ × b.G
abbrev Out := b.l.Group ⊕ b.Issue

def state : b.Out → a.S ⊕ a.Pending
  | .inl g => .inl (b.l.mark g.2)
  | .inr (_,_,z) => .inr (b.pending z)

def loose (g : b.Issue) :=
  insert g.1 (top g.2.1 (b.l.rest (b.shape g.2.2)))

def order : b.Out → Forest
  | .inl t => b.l.full t
  | .inr g => b.loose g

theorem size (z : b.Out) : (b.order z).size = n := by
  rcases z with t | ⟨x,s,g⟩
  · exact b.l.full_size t
  · simp only [order,loose,Forest.insert,Forest.single,size_pair,size_top,size_empty]
    have := b.l.ksize (b.shape g)
    omega

def onOut (t : Target) (c : Ctx) (w : b.Out → Prog) (f : a.S ⊕ a.Pending → ℝ) :=
  ∀ z, t.Paid (c.plug (b.order z)) (w z) (f (b.state z))

abbrev Act := ℕ → ℕ → b.l.S → b.l.Settle → (b.Out → Prog) → Prog
abbrev Open := ℕ → ℕ → b.G → (b.G → Prog) → b.l.Settle → Prog

structure Program where
  fill : Bool → b.l.Fill
  plain : Bool → ℕ → ℕ → b.l.O → b.l.Settle → (b.Out → Prog) → Prog
  refill : Bool → b.Open

def visit (d : b.Program) (delay : Bool) : b.Act
  | x,r,.inl (y,k),up,dn =>
    d.fill delay x y k (fun z => greater x r (up (.inl (y,z))) (dn (.inl (x,.inl (y,z)))))
      (fun z => dn (.inl (y,z)))
  | x,r,.inr t,up,dn => d.plain delay x r t up dn

def freeMark (g : b.G) : a.S := .inl (b.l.known (b.shape g))
def raised (x s : ℕ) (g : b.G) : b.l.Group := (x,.inl (s,b.shape g))

structure Valid (d : b.Program) : Prop where
  upper : ∀ (i : Bool) (t : Target) (c : Ctx) (x y : ℕ) (k : b.l.K) (u : b.l.Raise)
    (w : b.l.Settle) (f : a.Known → ℝ), c.Over y → c.Ahead x y → b.l.onOpen t c u f →
    t.Paid (c.plug (b.l.rest k)) (d.fill i x y k u w) ((a.J i (b.l.known k)).price f)
  lower : ∀ (i : Bool) (t : Target) (c : Ctx) (x y : ℕ) (k : b.l.K) (u : b.l.Raise)
    (w : b.l.Settle) (f : a.S → ℝ), c.Over y → b.l.onState t c w f →
    t.Paid (c.plug (insert x (b.l.rest k))) (d.fill i x y k u w) ((a.K i (b.l.known k)).price f)
  high : ∀ (i : Bool) (t : Target) (c : Ctx) (x r : ℕ) (z : b.l.O)
    (u : b.l.Settle) (w : b.Out → Prog) (f : a.S → ℝ),
    c.Over r → c.Ahead x r → b.l.onState t c u f →
    t.Paid (c.plug (b.l.bare z)) (d.plain i x r z u w) ((a.H i (b.l.other z)).price f)
  descend : ∀ (i : Bool) (t : Target) (c : Ctx) (x r : ℕ) (z : b.l.O)
    (u : b.l.Settle) (w : b.Out → Prog) (f : a.S ⊕ a.Pending → ℝ),
    c.Over r → b.onOut t c w f →
    t.Paid (c.plug (insert x (b.l.bare z))) (d.plain i x r z u w)
      ((a.L i (b.l.other z)).price f)
  carry : ∀ (i : Bool) (t : Target) (c : Ctx) (x s : ℕ) (g : b.G)
    (u : b.G → Prog) (w : b.l.Settle) (f : a.Pending → ℝ),
    c.Over s → c.Ahead x s →
    (∀ z, t.Paid (c.plug (b.l.rest (b.shape z))) (u z) (f (b.pending z))) →
    t.Paid (c.plug (b.l.rest (b.shape g))) (d.refill i x s g u w)
      ((a.pendingH i (b.pending g)).price f - 1)
  clear : ∀ (i : Bool) (t : Target) (c : Ctx) (x s : ℕ) (g : b.G)
    (u : b.G → Prog) (w : b.l.Settle) (f : a.S → ℝ) (extra : ℝ),
    (∀ z, t.Paid (c.plug (b.l.full (b.raised x s z))) (u z) (f (b.freeMark z) + extra)) →
    (∀ z, t.Paid (c.plug (b.l.full (s,z))) (w z) (f (b.l.mark z))) →
    t.Paid (c.plug (insert x (top s (b.l.rest (b.shape g))))) (d.refill i x s g u w)
      ((a.clear i (b.pending g)).price f + (Prob.reciprocal n).val * extra)

end Device

end
end HeapBounds.Upper
