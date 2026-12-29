import HeapBounds.ClosedDraw

/-!
# Vacant fill on the ordinary closed side

The comparison at an unmarked fifteen is included here. Its two
orientations, and both rank slots inside the winning seven, use the
continuation on the same marked output that determines the charge.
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

def vacant (w o : fifteen.S) (f : Price) := (Boundary.Paid.vacant (.d w o)).price f

def winPay (o : fifteen.S) (f : Price) := fun z => f (fifteen.dir z o)
def lowPay (o : fifteen.S) (f : Price) := fun z => f (fifteen.returned o z)

def upper15 (w b : seven.S) (g : fifteen.S → ℝ) :=
  1 + (seven.high true w).price (fun z => g (seven.dir z b))
def lower15 (w b : seven.S) (g : fifteen.S → ℝ) :=
  (Prob.reciprocal 15).combine (upper15 w b g)
    ((seven.low true w).price (fun z => g (seven.returned b z)))

theorem ordinary_price (w o : fifteen.S) (f : Price) :
    vacant w o f = (Prob.reciprocal 31).combine
      ((fifteen.high true w).price (winPay o f))
      ((fifteen.low true w).price (lowPay o f)) := by
  unfold vacant Boundary.Paid.vacant Level.vacant
  rw [Step.mix_price]
  rfl

theorem directed_price (w b : seven.S) (o : fifteen.S) (f : Price) :
    vacant (seven.dir w b) o f =
      (Prob.reciprocal 31).combine (upper15 w b (winPay o f))
        (lower15 w b (fun z => f (fifteen.unknown z o))) := by
  erw [ordinary_price]
  apply congrArg₂ (Prob.reciprocal 31).combine
  · change (seven.high true w).fee + (1:ℕ) +
        (seven.high true w).out.eval (fun z => f (fifteen.dir (seven.dir z b) o)) =
      1 + ((seven.high true w).fee +
        (seven.high true w).out.eval (fun z => f (fifteen.dir (seven.dir z b) o)))
    push_cast
    ring
  · let g := fun z => f (fifteen.unknown z o)
    change (fifteen.knownL true (.d w b)).price g = _
    change (Step.mix (Prob.reciprocal 15) (fifteen.knownH true (.d w b))
      ((fifteen.K true (.d w b)).lift (w:=7) (by decide))).price g = _
    rw [Step.mix_price]
    apply congrArg₂ (Prob.reciprocal 15).combine
    · change (seven.high true w).fee + (1:ℕ) +
          (seven.high true w).out.eval (fun z => g (seven.dir z b)) =
        1 + ((seven.high true w).fee + (seven.high true w).out.eval (fun z => g (seven.dir z b)))
      push_cast
      ring
    · rfl

theorem half_known (w b : seven.S) (g : fifteen.S → ℝ) :
    (fifteen.high true (seven.unknown w b)).price g = 1 +
      Prob.half.combine (upper15 w b g) (upper15 b w g) := by
  change Prob.half.combine ((seven.high true w).fee + (2:ℕ)) ((seven.high true b).fee + (2:ℕ)) +
    Prob.half.combine ((seven.high true w).out.eval fun z => g (seven.dir z b))
      ((seven.high true b).out.eval fun z => g (seven.dir z w)) = _
  simp only [Prob.half,Prob.reciprocal,Prob.combine,upper15,Step.price]
  push_cast
  ring

theorem ordered_price (w b : seven.S) (g : fifteen.S → ℝ) :
    (seven.orderedL true w b).price g = lower15 w b g := by
  unfold Level.orderedL lower15
  erw [Step.mix_price]
  apply congrArg₂ (Prob.reciprocal 15).combine
  · change (seven.high true w).fee + (1:ℕ) +
        (seven.high true w).out.eval (fun z => g (seven.dir z b)) =
      1 + ((seven.high true w).fee + (seven.high true w).out.eval (fun z => g (seven.dir z b)))
    push_cast
    ring
  · rfl

theorem half_unknown (w b : seven.S) (g : fifteen.S ⊕ fifteen.Pending → ℝ) :
    (fifteen.low true (seven.unknown w b)).price g = 1 +
      Prob.half.combine (lower15 w b (fun z => g (.inl z))) (lower15 b w (fun z => g (.inl z))) := by
  rw [← ordered_price,← ordered_price]
  exact mixCost (seven.orderedL true w b) (seven.orderedL true b w) (fun z => g (.inl z))

theorem plain_price (w b : seven.S) (o : fifteen.S) (f : Price) :
    vacant (seven.unknown w b) o f =
      1 + Prob.half.combine (vacant (seven.dir w b) o f) (vacant (seven.dir b w) o f) := by
  erw [ordinary_price,half_known,half_unknown,directed_price,directed_price]
  change (Prob.reciprocal 31).combine (1 + Prob.half.combine (upper15 w b (winPay o f))
      (upper15 b w (winPay o f))) (1 + Prob.half.combine
      (lower15 w b (fun z => f (fifteen.unknown z o)))
      (lower15 b w (fun z => f (fifteen.unknown z o)))) = _
  unfold Prob.combine
  ring

theorem add_price {S : Type} {n : ℕ} (x : Step S n) (g : S → ℝ) (c : ℝ) :
    x.price (fun z => c + g z) = c + x.price g := by
  rw [Step.price,Dist.add _ (fun _ => c) g,Dist.const,Step.price]
  ring

def endSide (y r : ℕ) (w b : Block) (o : Heap) : Reply
  | .high, z, k => greater y r
      (k (.node y .D (.node r .D z (.seven b)) o))
      (k (.node r .U (.node y .D z (.seven b)) o))
  | .low, z, k => k (.node r .U (.node w.root .U z (.seven b)) o)
  | .issue, z, k => k (.node r .U (.node w.root .Q z (.seven b)) o)

def closed (y r : ℕ) (w b : Block) (o : Heap) := visit y true (.seven w) (endSide y r w b o)

variable {s : Sample} {y r : ℕ} {w b : Block} {z : Ready}

theorem inside (s : Sample) (l : Word) : Keeps s l (fun t => t ⊆ s) :=
  fun _ _ _ => filter_subset _ _

theorem closed_side (a : Window s y ⟨r,w,b,true⟩) (o : Heap) (f : Price) :
    Means s (closed y r w b o) f
      (vacant (seven.dir (state7 w) (state7 b)) (read15 o) f) := by
  have ok (σ : Ranks 31) (hs : σ ∈ s) :
      value σ r > value σ w.root ∧ L7 w (value σ) := by
    have q := (l15_iff _ _).mp (a.good σ hs)
    exact ⟨q.1,q.2.2.1.1⟩
  have ratio : 31 * (high s y r).card = s.card := a.ratio
  rw [directed_price]
  unfold closed
  apply Means.split (by decide : 0 < 31) ratio
  · unfold upper15
    rw [← add_price]
    apply visitHigh (allAllowed w) (slice7 a.over) (inside _ _)
    · intro σ hs
      obtain ⟨h,k⟩ := mem_filter.mp hs
      exact ⟨lt_trans (ok σ h).1 k,(ok σ h).2⟩
    · intro S sub j m
      apply Means.gt (fun _ i => (mem_filter.mp (sub i)).2)
      exact Means.ret _ _ _
  · have q : Draw (low s y r) (y :: (w.keys ++ b.keys)) (L14 w b true) := a.under
    obtain ⟨m,j,k⟩ := slot7 q
    unfold lower15
    apply Means.split (by decide : 0 < 15) m
    · unfold upper15
      rw [← add_price]
      apply visitHigh (allAllowed w) j (inside _ _)
      · intro σ hs
        obtain ⟨h,n⟩ := mem_filter.mp hs
        exact ⟨n,(ok σ (mem_filter.mp h).1).2⟩
      · intro S sub i p
        apply Means.le (fun _ v => (mem_filter.mp (mem_filter.mp (sub v)).1).2)
        exact Means.ret _ _ _
    · apply visitLow (allAllowed w) k (inside _ _) (fun _ h => (mem_filter.mp h).2)
      exact fun _ _ _ => Means.ret _ _ _

theorem closed_all (a : Window s y z) (o : Heap) (f : Price) :
    Means s (fun k => directed y (.ready z) o k) f (vacant (state15 z) (read15 o) f) := by
  have eq := a.choose (fun w b => closed y z.root w b o) f
    (fun w b => vacant (seven.dir (state7 w) (state7 b)) (read15 o) f)
    (fun _ _ _ h => closed_side h o f)
  cases z with
  | mk r w b t =>
    cases t
    · change Means _ _ _ (vacant (seven.unknown (state7 w) (state7 b)) (read15 o) f)
      rw [plain_price]
      exact eq
    · exact eq
end Exact
end
end HeapBounds.HeldVisit.Posterior
#print axioms HeapBounds.HeldVisit.Posterior.Exact.closed_all
