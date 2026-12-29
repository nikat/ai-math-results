import HeapBounds.FrequencyExact

/-! Exact lotteries for the concrete level recursion. Lifting a step
and adding comparisons leave its output law unchanged. -/
namespace HeapBounds.Truncation.Concrete.Count
open Exact
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

structure Ready {n v c p : ℕ} (a : Level n v c p) where
  positive : 0 < n
  J : ∀ b x, Exact (a.J b x).out
  K : ∀ b x, Exact (a.K b x).out
  H : ∀ b x, Exact (a.H b x).out
  L : ∀ b x, Exact (a.L b x).out
  pending : ∀ b x, Exact (a.pendingH b x).out
  clear : ∀ b x, Exact (a.clear b x).out

namespace Ready
variable {n v c p : ℕ} {a : Level n v c p} (r : Ready a)

def high (b : Bool) : ∀ x, Exact (a.high b x).out
  | .inl x => (r.J b x).map Sum.inl
  | .inr t => r.H b t

def vacant (b : Bool) (x : a.Known) : Exact (a.vacant b x).out :=
  split n r.positive ((r.J b x).map Sum.inl) (r.K b x)

def low (b : Bool) : ∀ x, Exact (a.low b x).out
  | .inl x => (r.vacant b x).map Sum.inl
  | .inr t => r.L b t

def j (b : Bool) : ∀ x, Exact (a.j b x).out
  | .d x y => (r.high b x).map fun z => (Level.Directed.d z y : a.Directed)
  | .e i x y => (r.J b x).map fun z => (Level.Directed.e i z y : a.Directed)

def k (b : Bool) : ∀ x, Exact (a.k b x).out
  | .d x y => (r.low b x).map (a.returned y)
  | .e false x y => split (2*n) (Nat.mul_pos (by decide) r.positive)
      ((r.j b (.e false x y)).map Sum.inl) ((r.K b x).map (a.guardOut false y))
  | .e true x y => split (2*n) (Nat.mul_pos (by decide) r.positive)
      ((r.j b (.e true x y)).map Sum.inl) (split n r.positive
        ((r.J b x).map fun z => a.dir y (.inl z)) ((r.K b x).map (a.guardOut true y)))

def h (b : Bool) : ∀ x, Exact (a.h b x).out
  | .u x y => fair ((r.high b x).map fun z => a.dir z y) ((r.high b y).map fun z => a.dir z x)
  | .q x y => (r.pending (Level.delayAtQ n) x).map fun z => (Sum.inr (.q z y) : a.Next)

def ordered (b : Bool) (x y : a.S) : Exact (a.orderedL b x y).out :=
  split (2*n+1) (by omega) ((r.high b x).map fun z => a.dir z y) ((r.low b x).map (a.returned y))

def l (hp : p ≤ v+1) (b : Bool) : ∀ x, Exact (a.l hp b x).out
  | .u x y => (fair (r.ordered b x y) (r.ordered b y x)).map Sum.inl
  | .q x y => fair ((r.clear (Level.delayAtQ n) x).map fun z => (Sum.inr (z,y) : a.Next ⊕ (a.S × a.S)))
      ((r.clear (Level.delayAtQ n) x).map fun z => (Sum.inr (y,z) : a.Next ⊕ (a.S × a.S)))

def next (hp : p ≤ v+1) : Ready (a.next hp) where
  positive := by omega
  J := r.j
  K := r.k
  H := r.h
  L := r.l hp
  pending b x := (r.high b x.1).map fun z => (z,x.2)
  clear b x := r.ordered b x.1 x.2

end Ready

def base : Ready triple where
  positive := by decide
  J _ _ := point ()
  K _ _ := point (Sum.inr () : Unit ⊕ Unit)
  H b _ := by
    cases b
    · exact point (Sum.inl () : Unit ⊕ Unit)
    · exact point (Sum.inr () : Unit ⊕ Unit)
  L b _ := by
    cases b
    · exact split 3 (by decide) (point (Sum.inl (.inl ()) : (Unit ⊕ Unit) ⊕ Unit)) (point (Sum.inl (.inr ()) : (Unit ⊕ Unit) ⊕ Unit))
    · exact point (Sum.inr () : (Unit ⊕ Unit) ⊕ Unit)
  pending _ _ := point ()
  clear _ _ := split 3 (by decide) (point (Sum.inl () : Unit ⊕ Unit)) (point (Sum.inr () : Unit ⊕ Unit))

def level7 : Ready seven := base.next (by decide)
def level15 : Ready fifteen := level7.next (by decide)
def level31 : Ready thirtyOne := level15.next (by decide)

end
end HeapBounds.Truncation.Concrete.Count
