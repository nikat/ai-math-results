import HeapBounds.VisitKernel

/-!
# A recursive hierarchy of ordinary, guarded and deferred states

The parameter n counts keys, v bounds an open call, c bounds final
completion and p bounds the vacant fill of an outgoing deferred state.
The ordinary top high call costs one additional comparison.
-/
namespace HeapBounds.Truncation.Concrete
noncomputable section

/-- A block with a known second key supports open calls J and K.
The other regular blocks support ordinary H and L calls. Deferred
states carry a free root over a directed skeleton. -/
structure Level (n v c p : ℕ) where
  Known : Type
  Other : Type
  Pending : Type
  J : Bool → Known → Step Known v
  K : Bool → Known → Step (Known ⊕ Other) v
  H : Bool → Other → Step (Known ⊕ Other) (v+1)
  L : Bool → Other → Step ((Known ⊕ Other) ⊕ Pending) (v+1)
  pendingH : Bool → Pending → Step Pending (v+1)
  clear : Bool → Pending → Step (Known ⊕ Other) p
  finish : Known ⊕ Other → ℝ
  complete : ∀ x, finish x ∈ Set.Icc (0:ℝ) c

namespace Level

/-- A deferred child inherits the special rule at parent height at
least four. The index here is the number of keys in the child, not
the number in the parent. -/
def delayAtQ (childSize : ℕ) : Bool := decide (15 ≤ childSize)

theorem delayAtQ_height (h : ℕ) : delayAtQ (2^h - 1) = true ↔ 4 ≤ h := by
  rw [delayAtQ,decide_eq_true_eq]
  constructor
  · intro hp
    by_contra hn
    have : h ≤ 3 := by omega
    have le : (2:ℕ)^h ≤ 2^3 := Nat.pow_le_pow_right (by decide) this
    norm_num at le
    omega
  · intro hn
    have le : (2:ℕ)^4 ≤ 2^h := Nat.pow_le_pow_right (by decide) hn
    norm_num at le
    omega

variable {n v c p : ℕ} (a : Level n v c p)

abbrev S := a.Known ⊕ a.Other

def knownH (delay : Bool) (x : a.Known) : Step a.S (v+1) :=
  ((a.J delay x).map Sum.inl).tests 1

def knownL (delay : Bool) (x : a.Known) : Step a.S (v+1) :=
  Step.mix (Prob.reciprocal n) (a.knownH delay x) ((a.K delay x).lift (by omega))

def vacant (delay : Bool) (x : a.Known) : Step a.S v :=
  Step.mix (Prob.reciprocal n) ((a.J delay x).map Sum.inl) (a.K delay x)

def high (delay : Bool) : a.S → Step a.S (v+1)
  | .inl x => a.knownH delay x
  | .inr y => a.H delay y

def low (delay : Bool) : a.S → Step (a.S ⊕ a.Pending) (v+1)
  | .inl x => (a.knownL delay x).map Sum.inl
  | .inr y => a.L delay y

/-- Deleting the fictitious root changes the expected price by 1/n
even with a continuation depending on the entire output state. -/
theorem vacancy (delay : Bool) (x : a.Known) (f : a.S → ℝ) :
    (a.vacant delay x).price f = (a.knownL delay x).price f - 1/n := by
  rw [vacant,knownL,Step.mix_price,Step.mix_price]
  simp only [knownH,Step.price,Step.tests,Step.pay,
    Step.lift,Prob.combine,Prob.reciprocal,Nat.cast_one]
  ring

theorem open_kernel (hn : 1 < n) (delay : Bool) (x : a.Known) (f : a.S → ℝ) :
    (a.K delay x).price f =
    ((n:ℝ)*(a.knownL delay x).price f - (a.knownH delay x).price f) / ((n:ℝ)-1) := by
  have h : (1:ℝ) < n := by exact_mod_cast hn
  have nz : (n:ℝ) - 1 ≠ 0 := by linarith
  have pos : (n:ℝ) ≠ 0 := by linarith
  rw [knownL,Step.mix_price]
  simp only [Step.price,Step.lift,Prob.combine,Prob.reciprocal]
  field_simp
  ring

/-- A new directional state stores the winner first. A guarded one
stores the open group first, even for E₁. -/
inductive Directed
  | d (x y : a.S)
  | e (i : Bool) (x : a.Known) (y : a.S)

inductive Plain
  | u (x y : a.S)
  | q (x : a.Pending) (y : a.S)

abbrev Next := a.Directed ⊕ a.Plain

def dir (x y : a.S) : a.Next := .inl (.d x y)

def unknown (x y : a.S) : a.Next := .inr (.u x y)

def returned (y : a.S) : (a.S ⊕ a.Pending) → a.Next
  | .inl z => a.unknown z y
  | .inr g => .inr (.q g y)

def guardOut (i : Bool) (y z : a.S) : a.Next :=
  if i then a.dir y z else a.dir z y

def bit (i : Bool) : ℕ := if i then 1 else 0

theorem bit_le (i : Bool) : bit i ≤ 1 := by cases i <;> decide

def j (delay : Bool) : a.Directed → Step a.Directed (v+2)
  | .d x y => ((a.high delay x).map (fun z => .d z y)).lift (by omega)
  | .e i x y =>
    (((a.J delay x).map (fun z => .e i z y)).tests (bit i + 1)).lift
      (by have := bit_le i; omega)

/-- For K the top slot has already been removed. One of the
remaining 2n slots preserves the guard. On the other 2n−1 slots,
only E₁ has a middle case, of conditional probability 1/n. -/
def k (delay : Bool) : a.Directed → Step a.Next (v+2)
  | .d x y => ((a.low delay x).map (a.returned y)).lift (by omega)
  | .e i x y =>
    let upper : Step a.Next (v+2) := ((a.j delay (.e i x y)).map Sum.inl)
    let middle : Step a.Next (v+2) :=
      (((a.J delay x).map (fun z => a.dir y (.inl z))).tests 1).lift (by omega)
    let lower : Step a.Next (v+2) :=
      ((a.K delay x).map (a.guardOut i y)).lift (by omega)
    Step.mix (Prob.reciprocal (2*n)) upper
      (if i then Step.mix (Prob.reciprocal n) middle lower else lower)

def orderedL (delay : Bool) (x y : a.S) : Step a.Next (v+2) :=
  Step.mix (Prob.reciprocal (2*n+1))
    (((a.high delay x).map (fun z => a.dir z y)).tests 1)
    ((a.low delay x).map (a.returned y) |>.lift (by omega))

def h : Bool → a.Plain → Step a.Next (v+2+1)
  | delay, .u x y =>
    let choose (r s : a.S) : Step a.Next (v+2+1) :=
      ((a.high delay r).map (fun z => a.dir z s)).tests 2
    Step.mix Prob.half (choose x y) (choose y x)
  | _, .q x y =>
    (((a.pendingH (Level.delayAtQ n) x).map (fun z => .inr (.q z y))).tests 1).lift (by omega)

def l (hp : p ≤ v + 1) : Bool → a.Plain → Step (a.Next ⊕ (a.S × a.S)) (v+2+1)
  | delay, .u x y =>
    ((Step.mix Prob.half (a.orderedL delay x y) (a.orderedL delay y x)).map Sum.inl).tests 1
  | _, .q x y =>
    let cleared := a.clear (Level.delayAtQ n) x
    let charge := (1:ℝ) + (Prob.reciprocal (2*n)).val
    have hc : charge ∈ Set.Icc (0:ℝ) 2 := by
      have h := (Prob.reciprocal (2*n)).ok
      exact ⟨add_nonneg (by norm_num) h.1,by unfold charge; linarith [h.2]⟩
    let toss : Step (a.Next ⊕ (a.S × a.S)) p :=
      Step.mix Prob.half (cleared.map fun z => .inr (z,y)) (cleared.map fun z => .inr (y,z))
    ((toss.pay (u := 2) charge (by simpa using hc))).lift (by omega)

def pendingHigh (delay : Bool) (g : a.S × a.S) : Step (a.S × a.S) (v+2+1) :=
  (((a.high delay g.1).map (fun z => (z,g.2))).tests 1).lift (by omega)

def refill (delay : Bool) (g : a.S × a.S) : Step a.Next (v+1) :=
  Step.mix (Prob.reciprocal (2*n+1))
    ((a.high delay g.1).map fun z => a.dir z g.2)
    ((a.low delay g.1).map (a.returned g.2))

def finishNext : a.Next → ℝ
  | .inl (.d x y) | .inr (.u x y) => a.finish x + a.finish y
  | .inl (.e _ x y) => a.finish (.inl x) + a.finish y
  | .inr (.q x y) => (a.clear (Level.delayAtQ n) x).price a.finish + a.finish y

theorem finish_bound (x : a.Next) :
    a.finishNext x ∈ Set.Icc (0:ℝ) ((c+c+p:ℕ):ℝ) := by
  have pair (r s : a.S) :
      a.finish r + a.finish s ∈ Set.Icc (0:ℝ) ((c+c+p:ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_add]
    exact ⟨add_nonneg (a.complete _).1 (a.complete _).1,
      (add_le_add (a.complete _).2 (a.complete _).2).trans (le_add_of_nonneg_right (by positivity))⟩
  rcases x with (⟨r,s⟩|⟨i,r,s⟩)| (⟨r,s⟩|⟨r,s⟩)
  · exact pair _ _
  · exact pair _ _
  · exact pair _ _
  · have fee := (a.clear (Level.delayAtQ n) r).cap
    have b := (a.clear (Level.delayAtQ n) r).out.bounds a.complete
    have f := a.complete s
    simp only [finishNext,Step.price,Nat.cast_add,Set.mem_Icc] at *
    constructor <;> linarith

def next (hp : p ≤ v+1) : Level (2*n+1) (v+2) (c+c+p) (v+1) where
  Known := a.Directed
  Other := a.Plain
  Pending := a.S × a.S
  J := a.j
  K := a.k
  H := a.h
  L := a.l hp
  pendingH := a.pendingHigh
  clear := a.refill
  finish := a.finishNext
  complete := a.finish_bound

end Level
end
end HeapBounds.Truncation.Concrete

#print axioms HeapBounds.Truncation.Concrete.Level.vacancy
#print axioms HeapBounds.Truncation.Concrete.Level.open_kernel
#print axioms HeapBounds.Truncation.Concrete.Level.next
