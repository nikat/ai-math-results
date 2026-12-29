import HeapBounds.PosteriorCrown
import HeapBounds.VisitSystem

/-! Each state carries original labels for the positions strictly
below its root. The root and, where available, its known successor
are separate parameters of the comparison program. -/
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

structure Layout (a : Level n v h p) where
  K : Type
  O : Type
  known : K → a.Known
  other : O → a.Other
  rest : K → Forest
  bare : O → Forest
  ksize : ∀ z, (rest z).size + 2 = n
  osize : ∀ z, (bare z).size + 1 = n

namespace Layout
variable (l : Layout a)
abbrev S := (ℕ × l.K) ⊕ l.O
abbrev Group := ℕ × l.S

def mark : l.S → a.S
  | .inl (_,k) => .inl (l.known k)
  | .inr z => .inr (l.other z)

def body : l.S → Forest
  | .inl (i,k) => .top i (l.rest k)
  | .inr z => l.bare z

def full (g : l.Group) := top g.1 (l.body g.2)

theorem body_size (t : l.S) : (l.body t).size + 1 = n := by
  rcases t with ⟨_,k⟩|z
  · exact l.ksize k
  · exact l.osize z

theorem full_size (g : l.Group) : (l.full g).size = n := l.body_size g.2

abbrev Raise := l.K → Prog
abbrev Settle := l.S → Prog
abbrev Fill := ℕ → ℕ → l.K → l.Raise → l.Settle → Prog
abbrev Plain := ℕ → ℕ → l.O → l.Settle → (l.Group → Prog) → Prog
abbrev Visit := ℕ → ℕ → l.S → l.Settle → (l.Group → Prog) → Prog

structure Driver where
  fill : l.Fill
  plain : l.Plain

def visit (d : l.Driver) : l.Visit
  | x,r,.inl (y,k),up,dn =>
    d.fill x y k (fun z => greater x r (up (.inl (y,z))) (dn (x,.inl (y,z)))) (fun z => dn (y,z))
  | x,r,.inr t,up,dn => d.plain x r t up dn

def low (e : IsEmpty a.Pending) (s : a.S) :=
  (a.low true s).map (Sum.elim id (fun z => (e.false z).elim))

def onOpen (t : Target) (c : Ctx) (u : l.Raise) (f : a.Known → ℝ) :=
  ∀ z, t.Paid (c.plug (l.rest z)) (u z) (f (l.known z))

def onState (t : Target) (c : Ctx) (u : l.Settle) (f : a.S → ℝ) :=
  ∀ z, t.Paid (c.plug (l.body z)) (u z) (f (l.mark z))

def onGroup (t : Target) (c : Ctx) (u : l.Group → Prog) (f : a.S → ℝ) :=
  ∀ z, t.Paid (c.plug (l.full z)) (u z) (f (l.mark z.2))

def J (d : l.Fill) := ∀ (t : Target) (c : Ctx) (x y : ℕ) (k : l.K) (u : l.Raise)
    (w : l.Settle) (f : a.Known → ℝ), c.Over y → c.Ahead x y → l.onOpen t c u f →
    t.Paid (c.plug (l.rest k)) (d x y k u w) ((a.J true (l.known k)).price f)

def KLaw (d : l.Fill) := ∀ (t : Target) (c : Ctx) (x y : ℕ) (k : l.K) (u : l.Raise)
    (w : l.Settle) (f : a.S → ℝ), c.Over y → l.onState t c w f →
    t.Paid (c.plug (insert x (l.rest k))) (d x y k u w) ((a.K true (l.known k)).price f)

def H (d : ℕ → ℕ → l.S → l.Settle → (l.Group → Prog) → Prog) := ∀ (t : Target)
    (c : Ctx) (x r : ℕ) (z : l.S) (u : l.Settle) (w : l.Group → Prog) (f : a.S → ℝ),
    c.Over r → c.Ahead x r → l.onState t c u f →
    t.Paid (c.plug (l.body z)) (d x r z u w) ((a.high true (l.mark z)).price f)

def L (e : IsEmpty a.Pending) (d : l.Visit) := ∀ (t : Target) (c : Ctx)
    (x r : ℕ) (z : l.S) (u : l.Settle) (w : l.Group → Prog) (f : a.S → ℝ),
    c.Over r → l.onGroup t c w f →
    t.Paid (c.plug (insert x (l.body z))) (d x r z u w) ((low e (l.mark z)).price f)

structure Sound (e : IsEmpty a.Pending) (d : l.Driver) : Prop where
  upper : l.J d.fill
  lower : l.KLaw d.fill
  high : ∀ (t : Target) (c : Ctx) (x r : ℕ) (z : l.O) (u : l.Settle) (w : l.Group → Prog) (f : a.S → ℝ),
    c.Over r → c.Ahead x r → l.onState t c u f →
    t.Paid (c.plug (l.bare z)) (d.plain x r z u w) ((a.H true (l.other z)).price f)
  descend : ∀ (t : Target) (c : Ctx) (x r : ℕ) (z : l.O) (u : l.Settle) (w : l.Group → Prog) (f : a.S → ℝ),
    c.Over r → l.onGroup t c w f →
    t.Paid (c.plug (insert x (l.bare z))) (d.plain x r z u w)
      ((low e (.inr (l.other z))).price f)

end Layout

end
end HeapBounds.Upper
