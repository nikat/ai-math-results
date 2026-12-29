import HeapBounds.VisitSystem

/-!
# Order of the children of a plain state

An unexposed pair may be stored in either order. A directed pair, a
guard and a pending group retain their distinguished sides. This
relation lifts recursively through all six visit kernels, preserves
the closure price and permits a continuation depending on the output.
-/
namespace HeapBounds.Truncation.Concrete.Swap
noncomputable section

abbrev Rel (S : Type) := S → S → Prop

inductive Either {S T : Type} (R : Rel S) (Q : Rel T) : Rel (S ⊕ T)
  | l {a b} : R a b → Either R Q (.inl a) (.inl b)
  | r {a b} : Q a b → Either R Q (.inr a) (.inr b)

def Related {S : Type} (R : Rel S) (f g : S → ℝ) :=
  ∀ ⦃x y⦄, R x y → f x = g y

def Agree {S : Type} (R : Rel S) {m : ℕ} (a b : Step S m) : Prop :=
  ∀ ⦃f g⦄, Related R f g → a.price f = b.price g

namespace Agree
variable {S T : Type} {R : Rel S} {Q : Rel T} {m k : ℕ}
  {a b c d : Step S m}

theorem same {x y : S} (h : R x y) : Agree R (Step.pure x) (Step.pure y) :=
  fun _ _ e => congrArg ((0:ℝ) + ·) (e h)

theorem refl (a : Step S m) : Agree Eq a a := by
  intro f g h
  rw [show f = g from funext (fun _ => h rfl)]

theorem mix (h : Agree R a b) (u : Agree R c d) (p : Prob) :
    Agree R (Step.mix p a c) (Step.mix p b d) := by
  intro f g q
  rw [Step.mix_price,Step.mix_price,h q,u q]

theorem swap (h : Agree R a b) (u : Agree R c d) :
    Agree R (Step.mix Prob.half a c) (Step.mix Prob.half d b) := by
  intro f g q
  rw [Step.mix_price,Step.mix_price,h q,u q]
  simp only [Prob.combine,Prob.half,Prob.reciprocal]
  push_cast
  ring

theorem map {i j : S → T} (h : Agree R a b)
    (r : ∀ ⦃x y⦄, R x y → Q (i x) (j y)) : Agree Q (a.map i) (b.map j) := by
  intro f g q
  exact h (f := fun x => f (i x)) (g := fun y => g (j y)) (fun _ _ z => q (r z))

theorem bind {i j : S → Step T k} (h : Agree R a b)
    (r : ∀ ⦃x y⦄, R x y → Agree Q (i x) (j y)) : Agree Q (a.bind i) (b.bind j) := by
  intro f g q
  rw [Step.bind_price,Step.bind_price]
  exact h (fun _ _ z => r z q)

theorem lift (h : Agree R a b) {p : m ≤ k} :
    Agree R (a.lift p) (b.lift p) := fun _ _ q => h q

theorem pay (h : Agree R a b) {t : ℝ} {ht : t ∈ Set.Icc (0:ℝ) k} :
    Agree R (a.pay t ht) (b.pay t ht) := by
  intro f g q
  have z := h q
  simp only [Step.pay,Step.price] at *
  linarith

theorem tests (h : Agree R a b) (k : ℕ) : Agree R (a.tests k) (b.tests k) := h.pay

theorem fee (h : Agree R a b) : a.fee = b.fee := by
  have z := h (f := fun _ => 0) (g := fun _ => 0) (fun _ _ _ => rfl)
  simpa only [Step.price,Dist.const,add_zero] using z

theorem eval (h : Agree R a b) {f g : S → ℝ} (q : Related R f g) :
    a.out.eval f = b.out.eval g := by
  have z := h q
  rw [Step.price,Step.price,h.fee] at z
  exact add_left_cancel z

end Agree

variable {n v c p : ℕ} {a : Level n v c p}

structure Pattern (a : Level n v c p) where
  known : Rel a.Known
  plain : Rel a.Other
  pending : Rel a.Pending

namespace Pattern
variable (r : Pattern a)

abbrev state := Either r.known r.plain
abbrev returned := Either r.state r.pending

structure Law : Prop where
  J : ∀ d ⦃x y⦄, r.known x y → Agree r.known (a.J d x) (a.J d y)
  K : ∀ d ⦃x y⦄, r.known x y → Agree r.state (a.K d x) (a.K d y)
  H : ∀ d ⦃x y⦄, r.plain x y → Agree r.state (a.H d x) (a.H d y)
  L : ∀ d ⦃x y⦄, r.plain x y → Agree r.returned (a.L d x) (a.L d y)
  P : ∀ d ⦃x y⦄, r.pending x y → Agree r.pending (a.pendingH d x) (a.pendingH d y)
  clear : ∀ d ⦃x y⦄, r.pending x y → Agree r.state (a.clear d x) (a.clear d y)
  finish : Related r.state a.finish a.finish

inductive Dir : Rel a.Directed
  | d {x x' y y'} : r.state x x' → r.state y y' → Dir (.d x y) (.d x' y')
  | e {w x x' y y'} : r.known x x' → r.state y y' → Dir (.e w x y) (.e w x' y')

inductive Plain : Rel a.Plain
  | u {x x' y y'} : r.state x x' → r.state y y' → Plain (.u x y) (.u x' y')
  | rev {x x' y y'} : r.state x x' → r.state y y' → Plain (.u x y) (.u y' x')
  | q {x x' y y'} : r.pending x x' → r.state y y' → Plain (.q x y) (.q x' y')

abbrev pair : Rel (a.S × a.S) := fun x y => r.state x.1 y.1 ∧ r.state x.2 y.2
abbrev output := Either r.Dir r.Plain

def next (hp : p ≤ v + 1) : Pattern (a.next hp) :=
  ⟨r.Dir,r.Plain,r.pair⟩

variable {r}

theorem ret {x y : a.S} (s : r.state x y) {u w : a.S ⊕ a.Pending} (h : r.returned u w) :
    r.output (a.returned x u) (a.returned y w) := by
  cases h with
  | l i => exact .r (.u i s)
  | r i => exact .r (.q i s)

theorem guard {x y u w : a.S} (b : Bool) (s : r.state x y) (h : r.state u w) :
    r.output (a.guardOut b x u) (a.guardOut b y w) := by
  cases b
  · exact .l (.d h s)
  · exact .l (.d s h)

namespace Law
variable (h : r.Law) (d : Bool)
include h

theorem knownH {x y} (q : r.known x y) :
    Agree r.state (a.knownH d x) (a.knownH d y) :=
  ((h.J d q).map (fun _ _ e => Either.l e)).tests _

theorem high {x y} (q : r.state x y) :
    Agree r.state (a.high d x) (a.high d y) := by
  cases q with
  | l i => exact h.knownH d i
  | r i => exact h.H d i

theorem low {x y} (q : r.state x y) :
    Agree r.returned (a.low d x) (a.low d y) := by
  cases q with
  | l i =>
    simp only [Level.low,Level.knownL]
    exact ((h.knownH d i).mix (h.K d i).lift _).map (fun _ _ e => .l e)
  | r i => exact h.L d i

theorem vacant {x y} (q : r.known x y) :
    Agree r.state (a.vacant d x) (a.vacant d y) :=
  ((h.J d q).map (fun _ _ e => .l e)).mix (h.K d q) _

theorem j {x y} (q : r.Dir x y) :
    Agree r.Dir (a.j d x) (a.j d y) := by
  cases q with
  | d s t =>
    simp only [Level.j]
    exact ((h.high d s).map (fun _ _ m => .d m t)).lift
  | e s t =>
    simp only [Level.j]
    exact (((h.J d s).map (fun _ _ m => .e m t)).tests _).lift

theorem k {x y} (q : r.Dir x y) :
    Agree r.output (a.k d x) (a.k d y) := by
  cases q with
  | d s t =>
    simp only [Level.k]
    exact ((h.low d s).map (fun _ _ m => ret t m)).lift
  | @e b i j l m s t =>
    simp only [Level.k]
    apply Agree.mix
    · exact (h.j d (.e s t)).map (fun _ _ f => .l f)
    split
    · exact ((((h.J d s).map (fun _ _ u => Either.l (Dir.d t (.l u)))).tests _).lift).mix
        ((h.K d s).map (fun _ _ u => guard b t u)).lift _
    · exact ((h.K d s).map (fun _ _ u => guard b t u)).lift

theorem higher {x y} (q : r.Plain x y) :
    Agree r.output (a.h d x) (a.h d y) := by
  cases q with
  | u s t =>
    simp only [Level.h]
    apply Agree.mix
    · exact ((h.high d s).map (fun _ _ u => .l (.d u t))).tests _
    · exact ((h.high d t).map (fun _ _ u => .l (.d u s))).tests _
  | rev s t =>
    simp only [Level.h]
    apply Agree.swap
    · exact ((h.high d s).map (fun _ _ u => .l (.d u t))).tests _
    · exact ((h.high d t).map (fun _ _ u => .l (.d u s))).tests _
  | q s t =>
    simp only [Level.h]
    exact (((h.P _ s).map (fun _ _ u => .r (.q u t))).tests _).lift

theorem ordered {x x' y y'} (s : r.state x x') (t : r.state y y') :
    Agree r.output (a.orderedL d x y) (a.orderedL d x' y') := by
  unfold Level.orderedL
  apply Agree.mix
  · exact ((h.high d s).map (fun _ _ u => .l (.d u t))).tests _
  · exact ((h.low d s).map (fun _ _ u => ret t u)).lift

theorem lower (hp : p ≤ v+1) {x y} (q : r.Plain x y) :
    Agree (Either r.output r.pair) (a.l hp d x) (a.l hp d y) := by
  cases q with
  | u s t =>
    simp only [Level.l]
    apply Agree.tests
    exact ((h.ordered d s t).mix (h.ordered d t s) _).map (fun _ _ u => .l u)
  | rev s t =>
    simp only [Level.l]
    apply Agree.tests
    exact ((h.ordered d s t).swap (h.ordered d t s)).map (fun _ _ u => .l u)
  | q s t =>
    simp only [Level.l]
    apply Agree.lift
    apply Agree.pay
    apply Agree.mix
    · exact (h.clear _ s).map (fun _ _ u => .r ⟨u,t⟩)
    · exact (h.clear _ s).map (fun _ _ u => .r ⟨t,u⟩)

theorem pending {x y} (q : r.pair x y) :
    Agree r.pair (a.pendingHigh d x) (a.pendingHigh d y) :=
  ((h.high d q.1).map (fun _ _ u => ⟨u,q.2⟩)).tests _

theorem refill {x y} (q : r.pair x y) :
    Agree r.output (a.refill d x) (a.refill d y) := by
  unfold Level.refill
  apply Agree.mix
  · exact (h.high d q.1).map (fun _ _ u => .l (.d u q.2))
  · exact (h.low d q.1).map (fun _ _ u => ret q.2 u)

theorem complete : Related r.output a.finishNext a.finishNext := by
  intro x y q
  cases q with
  | l s =>
    cases s with
    | d i j => exact congrArg₂ (· + ·) (h.finish i) (h.finish j)
    | e i j => exact congrArg₂ (· + ·) (h.finish (.l i)) (h.finish j)
  | r s =>
    cases s with
    | u i j => exact congrArg₂ (· + ·) (h.finish i) (h.finish j)
    | rev i j =>
      rw [Level.finishNext,Level.finishNext,h.finish i,h.finish j,add_comm]
    | q i j => exact congrArg₂ (· + ·) (h.clear _ i h.finish) (h.finish j)

theorem next (hp : p ≤ v + 1) : (r.next hp).Law :=
  ⟨fun d _ _ => h.j d, fun d _ _ => h.k d, fun d _ _ => h.higher d,
    fun d _ _ => h.lower d hp, fun d _ _ => h.pending d, fun d _ _ => h.refill d,
    h.complete⟩

end Law

def exactPattern (a : Level n v c p) : Pattern a := ⟨Eq,Eq,Eq⟩

theorem exactState {x y : a.S} : (exactPattern a).state x y ↔ x = y := by
  constructor
  · intro t
    cases t with
    | l h => exact congrArg Sum.inl h
    | r h => exact congrArg Sum.inr h
  · intro e
    subst y
    cases x with
    | inl => exact .l rfl
    | inr => exact .r rfl

theorem exactReturn {x y : a.S ⊕ a.Pending} : (exactPattern a).returned x y ↔ x = y := by
  constructor
  · intro t
    cases t with
    | l h => exact congrArg Sum.inl (exactState.mp h)
    | r h => exact congrArg Sum.inr h
  · intro e
    subst y
    cases x with
    | inl => exact .l (exactState.mpr rfl)
    | inr => exact .r rfl

theorem exactLaw (a : Level n v c p) : (exactPattern a).Law := by
  have e : (exactPattern a).state = Eq := by funext x y; exact propext exactState
  have t : (exactPattern a).returned = Eq := by funext x y; exact propext exactReturn
  constructor
  · intro d x y h; cases h; exact Agree.refl _
  · rw [e]; intro d x y h; cases h; exact Agree.refl _
  · rw [e]; intro d x y h; cases h; exact Agree.refl _
  · rw [t]; intro d x y h; cases h; exact Agree.refl _
  · intro d x y h; cases h; exact Agree.refl _
  · rw [e]; intro d x y h; cases h; exact Agree.refl _
  · rw [e]; intro x y h; rw [h]

end Pattern

abbrev r3 := Pattern.exactPattern triple
abbrev r7 : Pattern seven := r3.next (by decide)
abbrev r15 : Pattern fifteen := r7.next (by decide)
abbrev r31 : Pattern thirtyOne := r15.next (by decide)
abbrev r63 : Pattern unsealed := r31.next (by decide)

theorem law3 : r3.Law := Pattern.exactLaw triple
theorem law7 : r7.Law := law3.next _
theorem law15 : r15.Law := law7.next _
theorem law31 : r31.Law := law15.next _
theorem law63 : r63.Law := law31.next _

end
end HeapBounds.Truncation.Concrete.Swap
#print axioms HeapBounds.Truncation.Concrete.Swap.Pattern.Law.next
#print axioms HeapBounds.Truncation.Concrete.Swap.law63
