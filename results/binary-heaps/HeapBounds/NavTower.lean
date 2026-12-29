import HeapBounds.NavShift
import HeapBounds.UpperOutput

/-! Iterate the comparison driver and its terminal program without
a height cutoff. The type of a group changes at each level. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Truncation.Routing
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest

structure Band where
  k : ℕ
  n : ℕ
  v : ℕ
  h : ℕ
  p : ℕ
  a : Level n v h p
  e : IsEmpty a.Pending
  l : Layout a
  d : l.Driver
  f : l.Ender
  sound : l.Sound e d
  closed : Layout.Closed f (k+1)
  hk : 5 ≤ k
  hn : 1 < n
  nk : n = 2^(k+1)-1

namespace Band

def rise (b : Band) : Band where
  k := b.k+1
  n := 2*b.n+1
  v := b.v+2
  h := b.h+b.h+b.p
  p := 0
  a := b.a.upper b.e
  e := Layout.noneAbove b.e
  l := b.l.next b.e
  d := b.l.climb b.e b.d
  f := Layout.raiseEnd b.e b.f
  sound := b.sound.raised
  closed := b.closed.raised _
  hk := b.hk.trans (Nat.le_succ _)
  hn := by have := b.hn; omega
  nk := by rw [pow_succ _ (b.k+1)]; have := b.nk; have := b.hn; omega

def up (b : Band) : ℕ → Band
  | 0 => b
  | j+1 => (up b j).rise

theorem height (b : Band) (j : ℕ) : (b.up j).k = b.k+j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg Nat.succ ih

def shift (b : Band) (r : ℕ) (u : b.l.Group) :=
  Layout.corrected b.a b.e b.k r (b.l.mark u.2)

def carry (b : Band) (t : Target) (c : Ctx) (w : b.l.Group → Prog) (z : ℝ) (r : ℕ) :=
  ∀ u, t.Paid (c.plug (b.l.full u)) (w u) (z+b.shift r u)

theorem merge (b : Band) (t : Target) (c : Ctx) (x : ℕ) (g u : b.l.Group)
    (w : b.rise.l.Group → Prog) (z : ℝ) (r : ℕ) (ok : b.rise.carry t c w z r) :
    t.Paid (c.plug (Forest.insert x (.pair (b.l.full g) (b.l.full u))))
      (b.l.merge b.e b.d x g u w)
      (z + (b.shift (r+1) g + b.shift (r+1) u)) :=
  b.sound.merge_shift t c x g u w z b.k r b.hk b.hn b.nk ok

def finish (b : Band) := Layout.output b.f

theorem end_cost (b : Band) : b.carry (target (b.k+1) b.n) .hole b.finish
    (Layout.debit b.k 0) 0 := by
  intro u
  apply (b.closed.output_ok u).change
  rw [shift,Layout.corrected,add_sub_cancel]
  change _ = (b.a.machine b.e).quote _ []
  simp only [Machine.quote,List.map_nil,Machine.charge,Machine.close,zero_add]
  rfl

open Realization
def eight : Band := ⟨8,511,25,296,0,layer8,e8,labels8,program8,halt8,sound8,done8,
  by decide,by decide,by decide⟩

end Band

end
end HeapBounds.Upper
