import HeapBounds.CutPrice

/-!
# A visit at an exposed seven with a continuation

For a known winning triple a low insertion compares against the larger
leaf. For an undirected winner the delayed call uses only the first leaf.
The unobserved labels can be carried through to a subsequent visit.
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

def pointed (r : ℕ) (a b : Triple) :=
  Heap.node r .D (.triple a) (.triple b)

def atom (a : Triple) := read3 (.triple a)

def pair (a b : Triple) : seven.S := triple.dir (atom a) (atom b)

def Can (delay : Bool) (a : Triple) := a.known ∨ delay

def Allowed (delay : Bool) (w : Block) :=
  Can delay w.first ∧ (w.known = false → Can delay w.other)

theorem allAllowed (w : Block) : Allowed true w :=
  ⟨.inr rfl,fun _ => .inr rfl⟩

theorem can_partner {w : Block} (h : kind w ≠ 2) (m : w.known → w.first.known) :
    Allowed (decide (kind w = 3)) w := by
  cases a : w.known <;> cases b : w.first.known <;> cases c : w.other.known <;>
    simp [Allowed,Can,kind,a,b,c] at *

theorem ordered3 (a b : Triple) (v : Val) :
    L6 a b true v ↔ Higher v a.root ([a.first,a.other] ++ b.keys) ∧ L2 a v ∧ L3 b v := by
  rw [higher_append,L6,L3]
  have eq := @high3 b v a.root
  constructor
  · rintro ⟨⟨⟨h,i⟩,j⟩,k⟩
    exact ⟨⟨h,(eq j).mpr (k rfl)⟩,i,j⟩
  · rintro ⟨⟨h,i⟩,j,k⟩
    exact ⟨⟨⟨h,j⟩,k⟩,fun _ => (eq k).mp i⟩

theorem ordered7 (w b : Block) (v : Val) :
    L14 w b true v ↔ Higher v w.root (below7 w ++ b.keys) ∧
      L6 w.first w.other w.known v ∧ L7 b v := by
  rw [higher_append,L14,L7]
  have eq := @high7 b v w.root
  constructor
  · rintro ⟨⟨⟨h,i⟩,j⟩,k⟩
    exact ⟨⟨h,(eq j).mpr (k rfl)⟩,i,j⟩
  · rintro ⟨⟨h,i⟩,j,k⟩
    exact ⟨⟨⟨h,j⟩,k⟩,fun _ => (eq k).mp i⟩

theorem leafChance {s : Sample} {a b : Triple} {x : ℕ}
    (z : Draw s (x :: (a.keys ++ b.keys)) (L6 a b true)) :
    (if a.known then 3 else 2) * (high (low s x a.root) x a.first).card =
      (low s x a.root).card := by
  have q := z.convert (List.Perm.refl _) (ordered3 a b)
  let p := (q.under ((local2 a).both (local3 b))).proj ((local2 a).free x) (local3 b)
  by_cases k : a.known
  · rw [ite_eq_left k]
    exact p.1.chance (local2 a) fun v h => by simp [Higher,h k]
  rw [ite_eq_right k]
  have r : Draw (low s x a.root) ([x,a.first] ++ [a.other]) (fun _ => True ∧ True) :=
    p.1.convert .rfl (by simp [L2,k])
  have t : LocalTo [a.first] (fun _ => True) := fun _ _ _ => Iff.rfl
  exact (r.proj (t.free x) (fun _ _ _ => Iff.rfl)).1.chance t (by simp [Higher])

def orderedFee (a b : Triple) (g : seven.S → ℝ) :=
  (Prob.reciprocal 7).combine (3 + g (pair a b))
    (if a.known then
      (Prob.reciprocal 3).combine (2 + g (triple.unknown d (atom b)))
        (1 + g (triple.unknown u (atom b)))
    else (3/2 + g (.inr (.q () (atom b)))))

theorem atom_eq (a : Triple) : atom a = if a.known then d else u := by
  unfold atom Heap.triple
  split <;> rfl

theorem fast {delay : Bool} {a : Triple} (h : Can delay a) (g : triple.S → ℝ) :
    (triple.high delay (atom a)).price g = 2 + g (atom a) := by
  rw [atom_eq]
  by_cases k : a.known
  · rw [ite_eq_left k]
    change (0 + (1:ℕ) + (1:ℕ) : ℝ) + g d = 2 + g d
    norm_num
  · rw [ite_eq_right k,h.resolve_left k]
    change (0 + (2:ℕ) : ℝ) + g u = 2 + g u
    norm_num

theorem ordered_eq {delay : Bool} {a b : Triple} (h : Can delay a) (g : seven.S → ℝ) :
    (triple.orderedL delay (atom a) (atom b)).price g = orderedFee a b g := by
  unfold Level.orderedL
  erw [Step.mix_price,orderedFee]
  apply congrArg₂ (Prob.reciprocal 7).combine
  · change (triple.high delay (atom a)).fee + (1:ℕ) +
      (triple.high delay (atom a)).out.eval (fun w => g (triple.dir w (atom b))) = _
    have j := fast h (fun w => g (triple.dir w (atom b)))
    unfold Step.price at j
    unfold pair
    push_cast
    linarith
  · rw [atom_eq a]
    by_cases k : a.known
    · rw [ite_eq_left k,ite_eq_left k]
      change (Prob.reciprocal 3).combine (0 + (1:ℕ) + (1:ℕ)) (0 + (1:ℕ)) +
        (Prob.reciprocal 3).combine (g (triple.unknown d (atom b)))
          (g (triple.unknown u (atom b))) = _
      unfold Prob.combine
      push_cast
      ring
    · rw [ite_eq_right k,ite_eq_right k,h.resolve_left k]
      change 0 + (3/2) + g (.inr (.q () (atom b))) = _
      ring

abbrev Reply := Return → Heap → Cmd Heap

def visit (x : ℕ) (delay : Bool) (w : Heap) (k : Reply) : Cmd Heap :=
  fun t => ordinary x delay 2 false w (fun r z => k r z t)

variable {s : Sample} {a b : Triple} {r x : ℕ} {delay : Bool}
    {k : Reply} {f : Price} {m : ℝ} {R : Sample → Prop}

theorem visitTop (h : Can delay a)
    (ok : ∀ σ ∈ s, value σ x > value σ r ∧ value σ r > value σ a.root ∧
      L3 a (value σ))
    (t : Means s (k .high (pointed r a b)) f m) :
    Means s (visit x delay (pointed r a b) k) f (3 + m) := by
  have g : ∀ σ ∈ s, value σ x > value σ r := fun _ i => (ok _ i).1
  have p : ∀ σ ∈ s, value σ x > value σ a.root :=
    fun _ i => lt_trans (ok _ i).2.1 (g _ i)
  have j : ∀ σ ∈ s, value σ x > value σ a.first :=
    fun _ i => lt_trans ((ok _ i).2.2.1 _ List.mem_cons_self) (p _ i)
  unfold visit pointed at *
  by_cases d : a.known
  · simp only [Heap.triple,ordinary,expose,atTriple,ascent,Heap.root,d,
      Bool.not_false,Bool.and_false,Bool.and_true,ite_false,ite_true,
      reduceCtorEq,decide_false,Bool.false_eq_true] at t ⊢
    exact (Means.gt j (Means.gt p (Means.gt g t))).changePrice (by ring)
  · have q := h.resolve_left d
    simp only [Heap.triple,ordinary,expose,atTriple,ascent,Heap.root,q,d,
      Bool.not_false,Bool.true_and,ite_true] at t ⊢
    exact (Means.gt j (Means.gt p (Means.gt g t))).changePrice (by ring)

theorem visitBottom (h : Can delay a) (z : Draw s (x :: (a.keys ++ b.keys)) (L6 a b true))
    (c : Keeps s (x :: (a.keys ++ b.keys)) R)
    (lt : ∀ σ ∈ s, ¬value σ x > value σ r)
    (g : seven.S → ℝ) (t : ∀ w S, R S → Means S (k .low w) f (g (read7 w))) :
    Means s (visit x delay (pointed r a b) k) f (orderedFee a b g) := by
  have w := z.chance (local6 _ _ _) (fun v q => ((ordered3 a b v).mp q).1)
  have l := leafChance z
  let above := high s x a.root
  let below := low s x a.root
  have first : ∀ σ ∈ above, value σ x > value σ a.first := by
    intro σ hs
    obtain ⟨hs,gt⟩ := mem_filter.mp hs
    exact lt_trans ((z.holds hs).1.1.1 _ List.mem_cons_self) gt
  have p : ∀ σ ∈ above, value σ x > value σ a.root := fun _ hs => (mem_filter.mp hs).2
  have j : ∀ σ ∈ above, ¬value σ x > value σ r :=
    fun _ hs => lt _ (mem_filter.mp hs).1
  have u : ∀ σ ∈ high below x a.first, ¬value σ x > value σ a.root :=
    fun _ hs => (mem_filter.mp (mem_filter.mp hs).1).2
  have y : R above := (c.win List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)).now
  have lowC := c.lose List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  have hi : R (high below x a.first) :=
    (lowC.win List.mem_cons_self (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))).now
  have lo : R (low below x a.first) :=
    (lowC.lose List.mem_cons_self (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))).now
  rw [orderedFee]
  apply Means.split (by decide : 0 < 7) w
  · have upper : Means above (k .low (pointed x a b)) f (g (pair a b)) := t _ _ y
    unfold visit pointed at *
    by_cases d : a.known
    · simp only [Heap.triple,ordinary,expose,atTriple,ascent,Heap.root,d,
        Bool.not_false,Bool.and_false,Bool.and_true,ite_false,ite_true,
        reduceCtorEq,decide_false,Bool.false_eq_true] at upper ⊢
      exact (Means.gt first (Means.gt p (Means.le j upper))).changePrice (by ring)
    · have q := h.resolve_left d
      simp only [Heap.triple,ordinary,expose,atTriple,ascent,Heap.root,q,d,
        Bool.not_false,Bool.true_and,ite_true] at upper ⊢
      exact (Means.gt first (Means.gt p (Means.le j upper))).changePrice (by ring)
  · unfold visit pointed
    by_cases d : a.known
    · rw [ite_eq_left d] at l ⊢
      simp only [Heap.triple,ordinary,expose,atTriple,ascent,Heap.root,d,
        Bool.not_false,Bool.and_false,Bool.and_true,ite_false,ite_true,
        reduceCtorEq,decide_false,Bool.false_eq_true]
      rw [show (2:ℝ) + g (triple.unknown Boundary.d (atom b)) =
          1 + (1 + g (triple.unknown Boundary.d (atom b))) by ring]
      apply Means.split (by decide : 0 < 3) l
      · apply Means.gt (fun _ hs => (mem_filter.mp hs).2)
        apply Means.le u
        exact t _ _ hi
      · apply Means.le (fun _ hs => (mem_filter.mp hs).2)
        exact t _ _ lo
    · have q := h.resolve_left d
      rw [ite_eq_right d] at l ⊢
      simp only [Heap.triple,ordinary,expose,atTriple,ascent,Heap.root,q,d,
        Bool.not_false,Bool.true_and,ite_true]
      let C := g (.inr (.q () (atom b)))
      rw [show (3/2:ℝ) + C = 1 + (Prob.reciprocal 2).combine (1+C) C by
        norm_num [Prob.combine,Prob.reciprocal]; ring]
      apply Means.branch (by decide : 0 < 2) l
      · apply Means.le u
        exact t _ _ hi
      · exact t _ _ lo
end Exact
end
end HeapBounds.HeldVisit.Posterior
#print axioms HeapBounds.HeldVisit.Posterior.Exact.visitBottom
