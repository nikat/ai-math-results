import HeapBounds.NavTower

/-! A binary assembly tree with labels at interior nodes and entire
physical groups at its leaves. Its code is a finite deterministic
comparison tree. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Truncation.Routing
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest


inductive Crown (b : Band) : ℕ → Type where
  | leaf (u : b.l.Group) : Crown b 0
  | join {j : ℕ} (x : ℕ) (s t : Crown b j) : Crown b (j+1)

namespace Crown
variable {b : Band} {j : ℕ}

def initial : {d : ℕ} → Crown b d → Forest
  | _, .leaf u => b.l.full u
  | _, .join x s t => Forest.insert x (.pair s.initial t.initial)

def price (r : ℕ) : {d : ℕ} → Crown b d → ℝ
  | _, .leaf u => b.shift r u
  | _, .join _ s t => s.price r + t.price r

def build : {d : ℕ} → Crown b d → ((b.up d).l.Group → Prog) → Prog
  | _, .leaf u, w => w u
  | _, @join _ j x s t, w =>
    s.build fun g => t.build fun u =>
      (b.up j).l.merge (b.up j).e (b.up j).d x g u w

theorem build_cost (s : Crown b j) (d : Target) (c : Ctx) (w : (b.up j).l.Group → Prog)
    (z : ℝ) (r : ℕ) (h : (b.up j).carry d c w z r) :
    d.Paid (c.plug s.initial) (s.build w) (z + s.price (j+r)) := by
  induction s generalizing c z r with
  | leaf u =>
    rw [Nat.zero_add]
    exact h u
  | @join j x s t ih it =>
    let a := b.up j
    let q := c.snd (single x)
    rw [price,show j+1+r = j+(r+1) by omega,
      show z + (s.price (j+(r+1)) + t.price (j+(r+1))) =
        z + t.price (j+(r+1)) + s.price (j+(r+1)) by ring]
    refine ih (q.fst t.initial) (fun g => t.build fun u => a.l.merge a.e a.d x g u w)
      (z + t.price (j+(r+1))) (r+1) ?_
    intro g
    refine (it (q.snd (a.l.full g)) (fun u => a.l.merge a.e a.d x g u w)
      (z + a.shift (r+1) g) (r+1) ?_).change ?_
    · intro u
      exact (a.merge d c x g u w z r h).change (by rw [add_assoc])
    · change z + a.shift (r+1) g + _ = z + _ + a.shift (r+1) g
      ring

def output (s : Crown b j) := s.build (b.up j).finish

theorem invoice (s : Crown b j) :
    (target (b.k+j+1) (2^(b.k+j+1)-1)).Paid s.initial s.output
      (Layout.debit (b.k+j) 0 + s.price j) := by
  have h := s.build_cost _ .hole _ _ _ (b.up j).end_cost
  rw [(b.up j).nk,b.height] at h
  exact h

#print axioms invoice
end Crown

end
end HeapBounds.Upper
