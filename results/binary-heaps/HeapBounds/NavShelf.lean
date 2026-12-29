import HeapBounds.NavFleetPrice

/-! A live group can be selected. A reserved group, or an output of
a fallback merge, can only participate in further ordinary merges. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Truncation.Routing
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest


open Realization

def Band.five : Band := ⟨5,63,19,37,0,layer5,e5,labels5,program5,halt5,sound5,done5,
  by decide,by decide,by decide⟩

structure Shelf where
  live : Band
  old : Band
  equal : live.k = old.k

namespace Shelf

def base : Shelf := ⟨Band.five,Band.five,rfl⟩
variable (s : Shelf)

def pool : Fleet where
  k := s.live.k
  n := s.live.n
  v := max s.live.v s.old.v
  h := max s.live.h s.old.h
  I := Bool
  band i := if i then s.live else s.old
  equal := by rintro (_|_); exact s.equal.symm; rfl
  exactSize := by
    rintro (_|_)
    · change s.old.n = s.live.n
      rw [s.old.nk,s.live.nk,s.equal]
    · rfl
  visits := by rintro (_|_); exact le_max_right _ _; exact le_max_left _ _
  finish := by rintro (_|_); exact le_max_right _ _; exact le_max_left _ _
  hk := s.live.hk
  hn := s.live.hn
  nk := s.live.nk

def next : Shelf := ⟨s.live.rise,s.pool.packed.rise,rfl⟩
def at6 := base.next
def at7 := at6.next
def at8 := at7.next

inductive Entry where
  | current (g : s.live.l.Group)
  | waiting (r : ℕ) (u : Reservation s.live)
  | retired (g : s.old.l.Group)

def group : s.Entry → s.pool.packed.l.Group
  | .current g => s.pool.keep true g
  | .waiting r u => s.pool.delay true r u
  | .retired g => s.pool.keep false g

def forest : s.Entry → Forest
  | .current g => s.live.l.full g
  | .waiting r u => s.live.l.full (r,u.start)
  | .retired g => s.old.l.full g

def price (d : ℕ) : s.Entry → ℝ
  | .current g => s.live.shift d g
  | .waiting _ u => iter s.live.k u.cost d [] - Layout.debit s.live.k d
  | .retired g => s.old.shift d g

theorem body (g : s.Entry) : s.pool.packed.l.full (s.group g) = s.forest g := by
  cases g <;> rfl

theorem bill (d : ℕ) (g : s.Entry) : s.pool.packed.shift d (s.group g) = s.price d g := by
  cases g with
  | current g => exact s.pool.keep_price true g d
  | waiting r u => exact s.pool.delay_price true r u d
  | retired g => exact s.pool.keep_price false g d

def fallback (x : ℕ) (g u : s.Entry) (w : s.next.Entry → Prog) :=
  let b := s.pool.packed
  b.l.merge b.e b.d x (s.group g) (s.group u) fun z => w (.retired z)

theorem default_merge (t : Target) (c : Ctx) (x : ℕ) (g u : s.Entry)
    (w : s.next.Entry → Prog) (z : ℝ) (d : ℕ)
    (ok : ∀ i, t.Paid (c.plug (s.next.forest (.retired i))) (w (.retired i))
      (z+s.next.price d (.retired i))) :
    t.Paid (c.plug (Forest.insert x (.pair (s.forest g) (s.forest u))))
      (s.fallback x g u w) (z + (s.price (d+1) g + s.price (d+1) u)) := by
  rw [← s.body,← s.body,← s.bill,← s.bill]
  exact s.pool.packed.merge t c x (s.group g) (s.group u) (fun i => w (.retired i)) z d ok

theorem conclude (d : ℕ) (xs : List ℕ) (gs : List s.Entry)
    (hx : xs.length = 2^d-1) (hg : gs.length = 2^d) :
    ∃ p, (target (s.live.k+d+1) (2^(s.live.k+d+1)-1)).Paid
      (.pair (stack (xs.map single)) (stack (gs.map s.forest))) p
      (fixed (s.live.k+d)*2^(s.live.k+d+1) + (gs.map (s.price d)).sum) := by
  have h := s.pool.packed.price d xs (gs.map s.group) hx (by simpa using hg)
  simp only [List.map_map,Function.comp_def,s.body,s.bill] at h
  exact ⟨_,h⟩

#print axioms default_merge
#print axioms conclude
end Shelf
end
end HeapBounds.Upper
