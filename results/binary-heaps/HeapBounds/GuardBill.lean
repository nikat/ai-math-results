import HeapBounds.GuardWindow

/-!
# Charge and output at a guarded partner call

After exposing the direction of the selected seven, an upper return
has cost three and keeps its marks. The second key may keep the guard,
displace it, or enter a lower slot. Both directions of a plain seven
are included.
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

def keepGuard (w b : seven.S) (o : fifteen.S) : thirtyOne.S :=
  .inl (.e true (.d w b) o)

def middleGuard (w b : seven.S) (o : fifteen.S) : thirtyOne.S :=
  fifteen.dir o (seven.dir w b)

def dropGuard (b : seven.S) (o : fifteen.S) (f : Price) (w : seven.S ⊕ seven.Pending) : ℝ :=
  f (fifteen.dir o (seven.returned b w))

def guardFee (i j : Triple) (b : seven.S) (o : fifteen.S) (f : Price) :=
  let w := pair i j
  let H := 5 + f (keepGuard w b o)
  let M := 4 + f (middleGuard w b o)
  let L := orderedFee i j (fun t => dropGuard b o f (.inl t))
  (Prob.reciprocal 31).combine H
    ((Prob.reciprocal 30).combine H ((Prob.reciprocal 15).combine M L))

theorem pairFast (i j : Triple) (g : seven.S → ℝ) :
    (seven.high true (pair i j)).price g = 3 + g (pair i j) :=
  hi_eq (allAllowed ⟨0,i,j,true,0⟩) g

theorem pairSlow (i j : Triple) (g : seven.S ⊕ seven.Pending → ℝ) :
    (seven.low true (pair i j)).price g = orderedFee i j (fun t => g (.inl t)) :=
  lo_eq (allAllowed ⟨0,i,j,true,0⟩) g

theorem pairGuard (i j : Triple) (b : seven.S) (o : fifteen.S) (f : Price) :
    guardPay o b f (pair i j) = guardFee i j b o f := by
  let w := pair i j
  let H := 5 + f (keepGuard w b o)
  let M := 4 + f (middleGuard w b o)
  let L := orderedFee i j (fun t => dropGuard b o f (.inl t))
  have hi : ((thirtyOne.J true (.e true (.d w b) o)).map Sum.inl).price f = H := by
    let g := fun t => f (keepGuard t b o)
    change (seven.high true w).fee + (1+1:ℕ) + (seven.high true w).out.eval g = 5 + g w
    have a : (seven.high true w).fee + (seven.high true w).out.eval g = 3 + g w :=
      pairFast i j g
    push_cast
    linarith
  have low : (thirtyOne.K true (.e true (.d w b) o)).price f =
      (Prob.reciprocal 30).combine H ((Prob.reciprocal 15).combine M L) := by
    change (Step.mix (Prob.reciprocal 30)
      ((thirtyOne.J true (.e true (.d w b) o)).map Sum.inl)
      (Step.mix (Prob.reciprocal 15)
        ((((fifteen.J true (.d w b)).map (fun z => fifteen.dir o (.inl z))).tests 1).lift (w:=8)
          (by decide))
        (((fifteen.K true (.d w b)).map (fifteen.guardOut true o)).lift (w:=8) (by decide)))).price f = _
    erw [Step.mix_price,hi,Step.mix_price]
    apply congrArg ((Prob.reciprocal 30).combine H)
    apply congrArg₂ (Prob.reciprocal 15).combine
    · let g := fun t => f (middleGuard t b o)
      change (seven.high true w).fee + (1:ℕ) + (seven.high true w).out.eval g = 4 + g w
      have a : (seven.high true w).fee + (seven.high true w).out.eval g = 3 + g w :=
        pairFast i j g
      push_cast
      linarith
    · exact pairSlow i j (dropGuard b o f)
  unfold guardPay Boundary.Paid.vacant Level.vacant
  rw [Step.mix_price,hi,low]
  rfl

def guardedReply (x y : ℕ) (w b : Block) (z : Ready) : Reply
  | .high, t, k =>
    let q := Heap.node y .D t (.seven b)
    greater z.root y (k (.node x .D (.ready z) q))
      (greater y x (k (.node y .E1 (q.set x) (.ready z))) (k (.node x .E1 q (.ready z))))
  | .low, t, k => k (.node x .D (.ready z) (.node w.root .U t (.seven b)))
  | .issue, t, k => k (.node x .D (.ready z) (.node w.root .Q t (.seven b)))

def guarded (x y : ℕ) (w b : Block) (z : Ready) :=
  visit y true (.seven w) (guardedReply x y w b z)

theorem guarded_eq (x y : ℕ) (w b : Block) (z : Ready) :
    guarded x y w b z = guardFill y true (.node x .D (.seven w) (.seven b)) (.ready z) := by
  funext k
  unfold guarded visit guardFill
  rw [ordinary,expose,ite_eq_left rfl]
  congr 1
  funext a t
  cases a <;> rfl

variable {s t : Sample} {x y : ℕ} {w b : Block} {z : Ready} {i j : Triple}

theorem keepBill (a : Guard s x y (exposed w i j) b z)
    (top : ∀ σ ∈ t, σ ∈ s ∧ value σ y > value σ z.root) (f : Price) :
    Means t (guarded x y (exposed w i j) b z) f
      (5 + f (keepGuard (pair i j) (state7 b) (state15 z))) := by
  let C := f (keepGuard (pair i j) (state7 b) (state15 z))
  rw [show 5 + C = 3 + (1 + (1 + C)) by ring]
  apply visitTop (a:=i) (b:=j) (r:=w.root) (.inr rfl)
  · intro σ h
    obtain ⟨_,p,m⟩ := a.ok (top _ h).1
    exact ⟨lt_trans p (top _ h).2,((l7_iff _ _).mp m).1,m.2.1.1⟩
  · apply Means.le (fun σ hs => not_lt_of_gt (top σ hs).2)
    apply Means.both y x
    · apply Means.gt (fun _ hs => (mem_filter.mp hs).2)
      exact Means.ret _ _ _
    · apply Means.le (fun _ hs => (mem_filter.mp hs).2)
      exact Means.ret _ _ _

theorem guardBill (a : Guard s x y (exposed w i j) b z) (f : Price) :
    Means s (guarded x y (exposed w i j) b z) f
      (guardPay (state15 z) (state7 b) f (pair i j)) := by
  rw [pairGuard]
  obtain ⟨p,q,t⟩ := a.slots
  obtain ⟨u,_,l⟩ := slot7 t
  unfold guardFee
  apply Means.split (by decide : 0 < 31) p
  · apply keepBill a
    intro σ h
    obtain ⟨h,m⟩ := mem_filter.mp h
    exact ⟨h,lt_trans (a.ok h).1 m⟩
  apply Means.split (by decide : 0 < 30) q
  · exact keepBill a (fun _ h => ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩) _
  apply Means.split (by decide : 0 < 15) u
  · let C := f (middleGuard (pair i j) (state7 b) (state15 z))
    rw [show 4 + C = 3 + (1 + C) by ring]
    apply visitTop (a:=i) (b:=j) (r:=w.root) (.inr rfl)
    · intro σ h
      obtain ⟨h,v⟩ := mem_filter.mp h
      have m := (a.ok (mem_filter.mp (mem_filter.mp h).1).1).2.2
      exact ⟨v,((l7_iff _ _).mp m).1,m.2.1.1⟩
    · apply Means.gt (fun _ h => a.strict (mem_filter.mp h).1)
      exact Means.ret _ _ _
  · apply visitBottom (delay:=true) (r:=w.root) (.inr rfl) l (inside _ _)
      (fun _ h => (mem_filter.mp h).2)
    exact fun _ _ _ => Means.ret _ _ _

theorem exposedBill {delay : Bool} (a : Guard s x y (exposed w i j) b z)
    (h : Can delay i) (f : Price) :
    Means s (visit x delay (pointed w.root i j) (finishOpen x y w b z)) f
      (3 + (1 + guardPay (state15 z) (state7 b) f (pair i j))) := by
  apply visitTop h
  · intro σ h
    obtain ⟨q,p,m⟩ := a.ok h
    exact ⟨lt_trans p q,((l7_iff _ _).mp m).1,m.2.1.1⟩
  apply Means.gt (fun _ h => (a.ok h).1)
  have g := guardBill a f
  rw [guarded_eq] at g
  exact g

theorem upper {delay : Bool} (a : Scene s x y w b z) (allow : Allowed delay w) (f : Price) :
    Means (high s x z.root) (active x y w b z delay) f ((goal w b z delay).guard.price f) := by
  unfold active
  rw [upperPrice,hi_eq allow,visit_eq]
  apply choose7 a.guard.slice
  exact fun _ _ _ c => exposedBill (a.guard.choose c) (c.can allow) f
end Exact
end
end HeapBounds.HeldVisit.Posterior
#print axioms HeapBounds.HeldVisit.Posterior.Exact.upper
