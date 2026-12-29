import HeapBounds.ClosedVisit

/-!
# Resolving the two ordinary partner rows

The low and middle branches first work in a selected open fourteen.
Each subcase leaves the second key free over the closed side with the
correct total slot count, even when the first insertion left a Q mark.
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

def act (w b : Block) : fifteen.Known := .d (state7 w) (state7 b)

def goal (w b : Block) (z : Ready) (delay : Bool) :=
  predicted (act w b) (state15 z) delay

def guardPay (o : fifteen.S) (b : seven.S) (f : Price) (t : seven.S) :=
  (Boundary.Paid.vacant (.e true (.d t b) o)).price f

def middlePay (o : fifteen.S) (b : seven.S) (f : Price) (t : seven.S) :=
  1 + vacant o (seven.dir t b) f

def bottomPay (o : fifteen.S) (b : seven.S) (f : Price) (t : seven.S ⊕ seven.Pending) :=
  vacant o (seven.returned b t) f

theorem middlePrice (w b : Block) (z : Ready) (delay : Bool) (f : Price) :
    (goal w b z delay).middle.price f =
      (seven.high delay (state7 w)).price (middlePay (state15 z) (state7 b) f) := by
  change ((((fifteen.J delay (act w b)).tests 1).bind
    fun t => Boundary.Paid.vacant (.d (state15 z) (.inl t)))).price f = _
  rw [Step.bind_price]
  let g := fun t => vacant (state15 z) (seven.dir t (state7 b)) f
  change ((seven.high delay (state7 w)).fee + (1:ℕ) +
    (seven.high delay (state7 w)).out.eval g) =
      (seven.high delay (state7 w)).price (fun z => 1 + g z)
  rw [add_price,Step.price]
  push_cast
  ring

theorem upperPrice (w b : Block) (z : Ready) (delay : Bool) (f : Price) :
    (goal w b z delay).guard.price f =
      (seven.high delay (state7 w)).price
        (fun t => 1 + guardPay (state15 z) (state7 b) f t) := by
  change ((((fifteen.J delay (act w b)).tests 1).bind
    fun t => Boundary.Paid.vacant (.e true t (state15 z)))).price f = _
  rw [Step.bind_price]
  let g := guardPay (state15 z) (state7 b) f
  change ((seven.high delay (state7 w)).fee + (1:ℕ) +
    (seven.high delay (state7 w)).out.eval g) =
      (seven.high delay (state7 w)).price (fun z => 1 + g z)
  rw [add_price,Step.price]
  push_cast
  ring

theorem bottomPrice (w b : Block) (z : Ready) (delay : Bool) (f : Price) :
    (goal w b z delay).low.price f =
      (seven.low delay (state7 w)).price (bottomPay (state15 z) (state7 b) f) := by
  change ((((fifteen.K delay (act w b)).lift (w:=7) (by decide)).bind
    fun t => Boundary.Paid.vacant (.d (state15 z) t))).price f = _
  rw [Step.bind_price]
  rfl

def finishOpen (x y : ℕ) (w b : Block) (z : Ready) : Reply
  | .high, t, k =>
    let side := Heap.node x .D t (.seven b)
    greater x z.root (guardFill y true side (.ready z) k)
      (directed y (.ready z) side k)
  | .low, t, k => directed y (.ready z) (.node w.root .U t (.seven b)) k
  | .issue, t, k => directed y (.ready z) (.node w.root .Q t (.seven b)) k

def active (x y : ℕ) (w b : Block) (z : Ready) (delay : Bool) :=
  visit x delay (.seven w) (finishOpen x y w b z)

theorem active_eq (x y : ℕ) (w b : Block) (z : Ready) (delay : Bool) :
    active x y w b z delay = partnerInsert x y delay (.ready z) w b := by
  funext k
  unfold active visit partnerInsert
  congr 1
  funext h t
  cases h <;> rfl

def Scene (s : Sample) (x y : ℕ) (w b : Block) (z : Ready) :=
  Draw s (y :: x :: z.root :: ((w.keys ++ b.keys) ++ (z.first.keys ++ z.other.keys)))
    (fun v => Higher v z.root ((w.keys ++ b.keys) ++ (z.first.keys ++ z.other.keys)) ∧
      L14 w b true v ∧ L14 z.first z.other z.known v)

variable {s : Sample} {x y : ℕ} {w b : Block} {z : Ready} {delay : Bool}

theorem Scene.lower (a : Scene s x y w b z) :
    Draw (low s x z.root) (x :: (w.keys ++ b.keys)) (L14 w b true) ∧
    Keeps (low s x z.root) (x :: (w.keys ++ b.keys)) (fun S => Window S y z) := by
  apply retain rfl ((local14 _ _ _).free x)
  unfold Scene at a
  have i := List.mem_cons_of_mem y (List.mem_cons_self (a:=x)
    (l:=z.root :: ((w.keys ++ b.keys) ++ (z.first.keys ++ z.other.keys))))
  have j := List.mem_cons_of_mem y (List.mem_cons_of_mem x (List.mem_cons_self (a:=z.root)
    (l:=((w.keys ++ b.keys) ++ (z.first.keys ++ z.other.keys)))))
  have ne : x ≠ z.root := fun e => (List.nodup_cons.mp
    (List.nodup_cons.mp a.unique).2).1 (e ▸ List.mem_cons_self)
  apply (a.below_of i j ne).convert ((List.Perm.swap _ _ _).cons _)
  have q (l : Word) (v : Val) : Higher v z.root (x :: l) ↔
      v z.root > v x ∧ Higher v z.root l := by simp [Higher]
  intro v
  rw [List.cons_append,q]
  tauto

theorem middle (a : Scene s x y w b z) (allow : Allowed delay w) (f : Price) :
    Means (high (low s x z.root) x w.root) (active x y w b z delay) f
      ((goal w b z delay).middle.price f) := by
  obtain ⟨q,c⟩ := a.lower
  have before := c.win (x:=x) (y:=w.root) List.mem_cons_self
    (List.mem_cons_of_mem _ List.mem_cons_self)
  have sides : below7 w ⊆ x :: (w.keys ++ b.keys) :=
    fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_cons_of_mem _ h))
  let t := high (low s x z.root) x w.root
  have k : Keeps t (below7 w) (fun S => S ⊆ t ∧ Window S y z) :=
    fun _ _ h => ⟨filter_subset _ _,before.sub sides _ h⟩
  rw [middlePrice]
  unfold active
  apply visitHigh allow (slot7 q).2.1 k
  · intro σ hs
    obtain ⟨hs,hx⟩ := mem_filter.mp hs
    exact ⟨hx,(q.holds hs).1.1⟩
  intro S h j m
  unfold middlePay
  apply Means.le (fun _ hs => (mem_filter.mp (mem_filter.mp (h.1 hs)).1).2)
  exact closed_all h.2 (.node x .D (pointed w.root j m) (.seven b)) f

theorem bottom (a : Scene s x y w b z) (allow : Allowed delay w) (f : Price) :
    Means (low (low s x z.root) x w.root) (active x y w b z delay) f
      ((goal w b z delay).low.price f) := by
  obtain ⟨q,c⟩ := a.lower
  have before := c.lose (x:=x) (y:=w.root) List.mem_cons_self
    (List.mem_cons_of_mem _ List.mem_cons_self)
  have sides : x :: below7 w ⊆ x :: (w.keys ++ b.keys) :=
    List.cons_subset_cons _ (fun _ h => List.mem_append_left _ (List.mem_cons_of_mem _ h))
  rw [bottomPrice]
  unfold active
  apply visitLow allow (slot7 q).2.2 (before.sub sides) (fun _ h => (mem_filter.mp h).2)
  exact fun t _ k => closed_all k (.node w.root .U t (.seven b)) f
end Exact
end
end HeapBounds.HeldVisit.Posterior
#print axioms HeapBounds.HeldVisit.Posterior.Exact.middle
#print axioms HeapBounds.HeldVisit.Posterior.Exact.bottom
