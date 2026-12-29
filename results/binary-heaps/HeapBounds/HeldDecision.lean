import HeapBounds.HeldInsertion

/-!
# The lower T price after the winning leaves have been exposed

The two successful comparisons leave the extra test against the
promoted root. Comparing the directions of the rebuilt seven and
its companion is then part of the next ordinary fill.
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
open Boundary (sevenOf)

variable {s : Sample} {t : Staged} {a c : Triple} {m : ℕ}

def pay (o : fifteen.S) (f : Price) (w : seven.S) :=
  vacant (seven.unknown w (sevenOf 2)) o f

def slots (o : fifteen.S) (f : Price) :=
  (Prob.reciprocal 7).combine (1 + (1 + (1 + pay o f (sevenOf 0))))
    ((Prob.reciprocal 3).combine (1 + (1 + pay o f (triple.unknown d u)))
      (1 + pay o f (sevenOf 2)))

def go (t : Staged) (a c : Triple) (m : ℕ) : Cmd Heap :=
  fun k => greater t.x a.first
    (greater t.x a.root (UpperT.pass t (up t.x a c (m+1)) k)
      (UpperT.pass t (mid t.x a c (m+1)) k))
    (UpperT.pass t (down t.x a c m) k)

theorem lead (win : Window s t.y ⟨t.held.win.root,up t.x a c m,t.held.alt,false⟩)
    (lt : ∀ σ ∈ s, ¬value σ t.x > value σ t.held.win.root) (hc : c.known = false)
    (hb : kind t.held.alt = 2) (f : Price) :
    Means s (UpperT.pass t (up t.x a c m)) f (1 + pay (state15 t.ready) f (sevenOf 0)) := by
  have q := closed_all win (.ready t.ready) f
  change Means _ _ _ (vacant (seven.unknown (state7 (up t.x a c m)) (state7 t.held.alt))
    (state15 t.ready) f) at q
  have i : state7 (up t.x a c m) = sevenOf 0 := by
    rw [state7_eq]
    change pair ⟨a.root,a.first,a.other,true⟩ c = _
    rw [pair,atom_eq,atom_eq,hc]
    rfl
  rw [i,show state7 t.held.alt = sevenOf 2 from UpperT.read_two _ hb] at q
  exact Means.le lt q

theorem center (win : Window s t.y ⟨t.held.win.root,mid t.x a c m,t.held.alt,false⟩)
    (hc : c.known = false) (hb : kind t.held.alt = 2) (f : Price) :
    Means s (UpperT.pass t (mid t.x a c m)) f (pay (state15 t.ready) f (triple.unknown d u)) := by
  have q := closed_all win (.ready t.ready) f
  change Means _ _ _ (vacant (seven.unknown (state7 (mid t.x a c m)) (state7 t.held.alt))
    (state15 t.ready) f) at q
  have i : state7 (mid t.x a c m) = triple.unknown d u := by
    rw [state7_eq]
    change plain7 ⟨t.x,a.first,a.other,true⟩ c = _
    rw [plain7,atom_eq,atom_eq,hc]
    rfl
  rw [i,show state7 t.held.alt = sevenOf 2 from UpperT.read_two _ hb] at q
  exact q

theorem base (win : Window s t.y ⟨t.held.win.root,down t.x a c m,t.held.alt,false⟩)
    (hc : c.known = false) (hb : kind t.held.alt = 2) (f : Price) :
    Means s (UpperT.pass t (down t.x a c m)) f (pay (state15 t.ready) f (sevenOf 2)) := by
  have q := closed_all win (.ready t.ready) f
  change Means _ _ _ (vacant (seven.unknown (state7 (down t.x a c m)) (state7 t.held.alt))
    (state15 t.ready) f) at q
  have i : state7 (down t.x a c m) = sevenOf 2 := by
    rw [state7_eq]
    change plain7 ⟨a.first,t.x,a.other,false⟩ c = _
    rw [plain7,atom_eq,atom_eq,hc]
    rfl
  rw [i,show state7 t.held.alt = sevenOf 2 from UpperT.read_two _ hb] at q
  exact q

theorem sorted (d : Inner s t.x t.y t.held.win.root t.held.alt t.ready a c true)
    (ha : a.known) (hc : c.known = false) (hb : kind t.held.alt = 2) (f : Price) (m : ℕ) :
    Means s (go t a c m) f (slots (state15 t.ready) f) := by
  have t' := Field.project d ((local6 _ _ _).free t.x)
  have first := t'.chance (local6 _ _ _) (fun v h => ((ordered3 a c v).mp h).1)
  have leaf := leafChance t'
  rw [ite_eq_left ha] at leaf
  obtain ⟨p,q,r⟩ := windows d ha m
  apply Means.split (by decide : 0 < 7) first
  · have high : ∀ σ ∈ Posterior.high s t.x a.root, value σ t.x > value σ a.first := by
      intro σ hs
      obtain ⟨hs,win⟩ := mem_filter.mp hs
      exact lt_trans ((t'.holds hs).1.1.1 _ List.mem_cons_self) win
    apply Means.gt high
    apply Means.gt (fun _ h => (mem_filter.mp h).2)
    exact lead (t:=t) p (fun _ h => Field.under d List.mem_cons_self _ (mem_filter.mp h).1) hc hb f
  · apply Means.split (by decide : 0 < 3) leaf
    · apply Means.gt (fun _ h => (mem_filter.mp h).2)
      apply Means.le (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2)
      exact center (t:=t) q hc hb f
    · apply Means.le (fun _ h => (mem_filter.mp h).2)
      exact base (t:=t) r hc hb f

end Insert
end Exact
end
end HeapBounds.HeldVisit.Posterior
#print axioms HeapBounds.HeldVisit.Posterior.Exact.Insert.sorted
