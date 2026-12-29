import HeapBounds.NavRows
import HeapBounds.SortingArrange

/-! Each scheduled slot retains its position. The active pairs
are executed in order. Other slots are returned as deferred jobs
with a single null mark. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Truncation.Routing
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest

namespace Wake
variable {n v h p : ℕ} {a : Level n v h p} {l : Layout a}

open Inventory Inventory.Pairing

structure Policy (s : Shelf) where
  D : Turn s.live.l
  q : s.live.a.S → Bool
  test : s.live.a.Pair → Bool
  hv : s.live.v+2+1 ≤ visitBound (s.live.k+1)
  hc : ((s.live.h+s.live.h+s.live.p:ℕ):ℝ) ≤ finishBound (s.live.k+1)
  paths : ∀ r α, s.live.l.Paths r α s.live.d

namespace Policy
variable {s : Shelf} (p : Policy s) (d : ℕ)

abbrev Input (s : Shelf) (d : ℕ) := ℕ × Duo (Row s (d+1))
abbrev Waiting (s : Shelf) (d : ℕ) := (Kind × Job s.live) ⊕ Parcel s.next d
abbrev Result (s : Shelf) (d : ℕ) := (Kind × s.next.live.l.Group) ⊕ Parcel s.next d
abbrev Mark (s : Shelf) := Option (Kind × s.live.a.Next)

def output : Result s d → Row s.next d
  | .inl y => row s d p.D p.q p.test y
  | .inr v => .inr v

def mark : Result s d → Mark s
  | .inl y => some (y.1,s.next.live.l.mark y.2.2)
  | .inr _ => none

def nextLabel (normal : s.live.a.Next → s.live.a.Next) (fallback : s.live.a.Next) :
    Mark s → Tag s.live.a.Next
  | some y => rawLabel s p.q normal fallback y
  | none => (.retired,fallback)

theorem mark_label (normal : s.live.a.Next → s.live.a.Next) (fallback : s.live.a.Next)
    (y : Result s d) :
    Row.label normal fallback (p.output d y) = p.nextLabel normal fallback (mark d y) := by
  cases y with
  | inl y => exact row_label s d p.D p.q p.test normal fallback y
  | inr _ => rfl

def dispatch : Input s d → Waiting s d
  | (r,.designated,.inl (_,x),.inl (_,y)) =>
    .inr (Parcel.designated s d p.D p.hv p.hc r x y)
  | (r,.left,.inl (_,x),.inl (_,y)) => .inl (.left,⟨r,x,y⟩)
  | (r,.keep,.inl (_,x),.inl (_,y)) => .inl (.keep,⟨r,x,y⟩)
  | (r,_,x,y) => .inr (Parcel.merge r (Row.parcel x) (Row.parcel y))

def stock : Waiting s d → Forest
  | .inl (_,j) => j.before
  | .inr v => v.before

theorem before (r : ℕ) (z : Duo (Row s (d+1))) :
    stock d (p.dispatch d (r,z)) =
      Forest.insert r (.pair (Row.before z.2.1) (Row.before z.2.2)) := by
  rcases z with ⟨u,x,y⟩
  cases u <;> cases x <;> cases y <;> rfl

def ordinary := (pass s.live p.paths).tag Kind

def pending : Task (Waiting s d) (Mark s) (Result s d) where
  before := stock d
  after y := Row.before (p.output d y)
  mark := mark d
  code := fun i w => match i with
    | .inl j => p.ordinary.code j (fun y => w (.inl y))
    | .inr v => w (.inr v)
  law := fun i => match i with
    | .inl j => (p.ordinary.law j).map some
    | .inr _ => Dist.point none
  fee := fun i => match i with
    | .inl j => p.ordinary.fee j
    | .inr _ => 0
  path := by
    rintro (j|v) r
    · exact (p.ordinary.path j r).bind (X:=fun x (w : Result s d → Prog) => w (.inl x)) (fun _ => Path.stop _ _)
    · exact Path.stop _ _
  ok := by
    rintro (j|v) t c w f h
    · apply p.ordinary.ok j t c (fun y => w (.inl y)) (fun u => f (some u))
      intro y
      have e := h (.inl y)
      change t.Paid (c.plug (Row.before (row s d p.D p.q p.test y))) _ _ at e
      erw [row_order s d p.D p.q p.test y] at e
      exact e
    · exact (h (.inr v)).change (zero_add _).symm

def task : Task (Input s d) (Mark s) (Result s d) where
  before i := (p.pending d).before (p.dispatch d i)
  after := (p.pending d).after
  mark := mark d
  code i := (p.pending d).code (p.dispatch d i)
  law i := (p.pending d).law (p.dispatch d i)
  fee i := (p.pending d).fee (p.dispatch d i)
  path i := (p.pending d).path (p.dispatch d i)
  ok i := (p.pending d).ok (p.dispatch d i)

#print axioms task
end Policy
end Wake
end
end HeapBounds.Upper
