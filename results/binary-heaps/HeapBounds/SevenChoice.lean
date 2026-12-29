import HeapBounds.ExposedSeven

/-!
# Exposing a seven inside a larger conditional sample

An unresolved direction is a fair comparison between two triples.
The direction may be revealed before or after sampling any unrelated
part of the order. In each orientation we retain a uniform conditional
draw on the complete original set of labels.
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

abbrev six (w : Block) := L6 w.first w.other w.known

def fee7 (w : Block) (m : Triple → Triple → ℝ) :=
  if w.known then m w.first w.other
  else 1 + Prob.half.combine (m w.first w.other) (m w.other w.first)

def reveal7 (w : Block) (q : Triple → Triple → Cmd Heap) : Cmd Heap :=
  if w.known then q w.first w.other
  else fun k => greater w.first.root w.other.root (q w.first w.other k) (q w.other w.first k)

inductive Picks (s : Sample) (w : Block) : Sample → Triple → Triple → Prop
  | fixed (h : w.known) : Picks s w s w.first w.other
  | left (h : w.known = false) : Picks s w (high s w.first.root w.other.root) w.first w.other
  | right (h : w.known = false) : Picks s w (low s w.first.root w.other.root) w.other w.first

variable {s t : Sample} {w : Block} {a b : Triple} {f : Price}
  {delay : Bool} {x : ℕ} {R : Sample → Prop}

namespace Picks

theorem perm (c : Picks s w t a b) : (below7 w).Perm (a.keys ++ b.keys) := by
  cases c with
  | fixed | left => rfl
  | right => exact List.perm_append_comm

theorem can (c : Picks s w t a b) (h : Allowed delay w) : Can delay a := by
  cases c with
  | fixed | left => exact h.1
  | right j => exact h.2 j

theorem old (c : Picks s w t a b) {v : Val} (h : L6 a b true v) : six w v := by
  cases c with
  | fixed | left => exact ⟨h.1,fun _ => h.2 rfl⟩
  | right j => exact ⟨h.1.symm,by simp [j]⟩

theorem subset (c : Picks s w t a b) : t ⊆ s := by
  cases c with
  | fixed => exact Finset.Subset.refl _
  | left | right => exact filter_subset _ _

theorem retained {l : Word} (c : Picks s w t a b) (e : below7 w ⊆ l) (k : Keeps s l R) :
    Keeps t l R := by
  cases c with
  | fixed => exact k
  | left => exact k.win (e (List.mem_append_left _ List.mem_cons_self))
              (e (List.mem_append_right _ List.mem_cons_self))
  | right => exact k.lose (e (List.mem_append_left _ List.mem_cons_self))
              (e (List.mem_append_right _ List.mem_cons_self))

theorem condition {l : Word} {P : Condition} (c : Picks s w t a b)
    (e : (below7 w).Sublist l) (draw : Draw s l P) (h : ∀ v, P v → six w v) :
    Draw t l (fun v => P v ∧ L6 a b true v) := by
  have i : w.first.root ∈ l := e.subset (List.mem_append_left _ List.mem_cons_self)
  have j : w.other.root ∈ l := e.subset (List.mem_append_right _ List.mem_cons_self)
  cases c with
  | fixed p =>
    exact draw.convert .rfl fun v =>
      ⟨fun q => ⟨q,(h v q).1,fun _ => (h v q).2 p⟩,And.left⟩
  | left =>
    exact (draw.win i j).convert .rfl fun v =>
      ⟨fun q => ⟨q.1,(h v q.1).1,fun _ => q.2⟩,fun q => ⟨q.1,q.2.2 rfl⟩⟩
  | right =>
    have nd := draw.unique.sublist e
    have ne : w.first.root ≠ w.other.root :=
      (List.nodup_append.mp nd).2.2 _ List.mem_cons_self _ List.mem_cons_self
    exact (draw.below_of i j ne).convert .rfl fun v =>
      ⟨fun q => ⟨q.1,(h v q.1).1.symm,fun _ => q.2⟩,fun q => ⟨q.1,q.2.2 rfl⟩⟩

end Picks

theorem choose7 (z : Draw s (below7 w) (six w)) (q : Triple → Triple → Cmd Heap)
    (m : Triple → Triple → ℝ)
    (step : ∀ a b t, Picks s w t a b → Means t (q a b) f (m a b)) :
    Means s (reveal7 w q) f (fee7 w m) := by
  unfold reveal7 fee7
  by_cases j : w.known
  · rw [ite_eq_left j,ite_eq_left j]
    exact step _ _ _ (.fixed j)
  rw [ite_eq_right j,ite_eq_right j]
  have d : Draw s (w.first.keys ++ w.other.keys) (fun v => L3 w.first v ∧ L3 w.other v) :=
    z.convert .rfl (by simp [six,L6,j])
  have eq := d.fair (local3 _) (local3 _) (fun _ h => h.1) (fun _ h => h.1) rfl
  exact Means.branch (by decide : 0 < 2) eq
    (step _ _ _ (.left (Bool.eq_false_iff.mpr j))) (step _ _ _ (.right (Bool.eq_false_iff.mpr j)))

def state7 (w : Block) := read7 (.seven w)
def state15 (u : Ready) := read15 (.ready u)

def plain7 (a b : Triple) : seven.S := triple.unknown (atom a) (atom b)

theorem state7_eq (w : Block) :
    state7 w = if w.known then pair w.first w.other else
      plain7 w.first w.other := by
  unfold state7 Heap.seven
  split_ifs <;> rfl

theorem visit_eq (w : Block) (x : ℕ) (delay : Bool) (k : Reply) :
    visit x delay (.seven w) k =
      reveal7 w (fun a b => visit x delay (pointed w.root a b) k) := by
  unfold reveal7 visit Heap.seven
  split_ifs <;> rfl

theorem hi_eq (h : Allowed delay w) (g : seven.S → ℝ) :
    (seven.high delay (state7 w)).price g =
      fee7 w (fun a b => 3 + g (pair a b)) := by
  rw [state7_eq,fee7]
  have p := fast h.1 (fun z => g (triple.dir z (atom w.other)))
  rw [Step.price] at p
  by_cases yes : w.known
  · rw [ite_eq_left yes,ite_eq_left yes]
    change (triple.high delay (atom w.first)).fee + (1:ℕ) +
      (triple.high delay (atom w.first)).out.eval
        (fun z => g (triple.dir z (atom w.other))) = _
    unfold pair
    push_cast
    linarith
  · rw [ite_eq_right yes,ite_eq_right yes]
    have q := fast (h.2 (Bool.eq_false_iff.mpr yes)) (fun z => g (triple.dir z (atom w.first)))
    rw [Step.price] at q
    change Prob.half.combine ((triple.high delay (atom w.first)).fee + (2:ℕ))
        ((triple.high delay (atom w.other)).fee + (2:ℕ)) +
      Prob.half.combine ((triple.high delay (atom w.first)).out.eval
        (fun z => g (triple.dir z (atom w.other))))
        ((triple.high delay (atom w.other)).out.eval (fun z => g (triple.dir z (atom w.first)))) = _
    simp only [pair,Prob.combine,Prob.half,Prob.reciprocal]
    push_cast
    linarith

theorem mixCost {S : Type} {n : ℕ} (l r : Step S n) (g : S → ℝ) :
    (Step.mix Prob.half l r).fee + (1:ℕ) + (Step.mix Prob.half l r).out.eval g =
      1 + Prob.half.combine (l.price g) (r.price g) := by
  rw [← Step.mix_price,Step.price]
  push_cast
  ring

theorem lo_eq (h : Allowed delay w) (j : seven.S ⊕ seven.Pending → ℝ) :
    let g := fun z => j (.inl z)
    (seven.low delay (state7 w)).price j =
      fee7 w (fun a b => orderedFee a b g) := by
  intro g
  rw [state7_eq,fee7]
  by_cases yes : w.known
  · rw [ite_eq_left yes,ite_eq_left yes]
    exact ordered_eq h.1 g
  · rw [ite_eq_right yes,ite_eq_right yes]
    let l := triple.orderedL delay (atom w.first) (atom w.other)
    let r := triple.orderedL delay (atom w.other) (atom w.first)
    change (Step.mix Prob.half l r).fee + (1:ℕ) + (Step.mix Prob.half l r).out.eval g = _
    rw [← ordered_eq (delay:=delay) h.1 g,← ordered_eq (delay:=delay)
      (h.2 (Bool.eq_false_iff.mpr yes)) g]
    exact mixCost l r g

theorem visitHigh {k : Reply} (h : Allowed delay w)
    (z : Draw s (below7 w) (six w)) (c : Keeps s (below7 w) R)
    (ok : ∀ σ ∈ s, value σ x > value σ w.root ∧ L7 w (value σ))
    (g : seven.S → ℝ)
    (next : ∀ S, R S → ∀ a b, Means S (k .high (pointed w.root a b)) f (g (pair a b))) :
    Means s (visit x delay (.seven w) k) f ((seven.high delay (state7 w)).price g) := by
  rw [hi_eq h,visit_eq]
  apply choose7 z
  intro a b t i
  apply visitTop (i.can h) _ (next _ (i.retained (List.Subset.refl _) c).now a b)
  intro σ hs
  have m := ok _ (i.subset hs)
  have q := i.condition (.refl _) z (fun _ h => h)
  exact ⟨m.1,m.2.1 _ (i.perm.mem_iff.mpr (List.mem_append_left _ List.mem_cons_self)),
    (q.holds hs).2.1.1⟩

theorem visitLow {k : Reply} (h : Allowed delay w)
    (z : Draw s (x :: below7 w) (six w)) (c : Keeps s (x :: below7 w) R)
    (lt : ∀ σ ∈ s, ¬value σ x > value σ w.root)
    (j : seven.S ⊕ seven.Pending → ℝ)
    (next : ∀ z S, R S → Means S (k .low z) f (j (.inl (read7 z)))) :
    Means s (visit x delay (.seven w) k) f ((seven.low delay (state7 w)).price j) := by
  have r := z.discard (local6 _ _ _)
  rw [lo_eq h,visit_eq]
  apply choose7 r
  intro a b t i
  have p := i.perm.cons x
  have m := i.condition (List.sublist_cons_of_sublist _ (.refl _)) z (fun _ h => h)
  have q : Draw t (x :: (a.keys ++ b.keys)) (L6 a b true) :=
    m.convert p fun _ => ⟨And.right,fun x => ⟨i.old x,x⟩⟩
  have cnt := i.retained (fun _ hj => List.mem_cons_of_mem _ hj) c
  exact visitBottom (i.can h) q (cnt.sub (fun _ hi => p.mem_iff.mpr hi))
    (fun _ hs => lt _ (i.subset hs)) (fun z => j (.inl z)) next
end Exact
end
end HeapBounds.HeldVisit.Posterior
#print axioms HeapBounds.HeldVisit.Posterior.Exact.visitLow
#print axioms HeapBounds.HeldVisit.Posterior.Exact.visitHigh
