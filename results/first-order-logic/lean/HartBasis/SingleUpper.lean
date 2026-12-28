import HartBasis.Derivation

/-!
A single schema deriving Hart's five laws. The syntactic relation below
shares only the formula type, renamings and structural rules with the
auxiliary derivation. The last step translates derivations from that system
by proving its two nonstructural constructors here.
-/
namespace HartBasis

open F
local infixr:65 " ⋏ " => F.meet

/-- The bound slot is 0. The independent formula x and the parameters
of Y move up by one. The two arguments of Y receive (a,a) and (b,0). -/
def singleRhs (x Y : F) (a b : Nat) : F :=
  ex (neg (neg (wk x)) ⋏
      neg (wk (eqv a b ⋏ diag Y a) ⋏ neg (wk x ⋏ fresh Y b)))

/-- Ordinary semantics of the schema. The witness is the value of a. -/
theorem soundL {U : Type} (x : Prop) (Y : U → U → Prop) (a b : U) :
    x ↔ ∃ u, ¬¬x ∧ ¬((a = b ∧ Y a a) ∧ ¬(x ∧ Y b u)) := by
  constructor
  · intro hx
    refine ⟨a, fun hn => hn hx, ?_⟩
    rintro ⟨⟨rfl, hy⟩, hn⟩
    exact hn ⟨hx, hy⟩
  · rintro ⟨_, h, _⟩
    exact Classical.byContradiction h

/-- A reversible derivation using only structural moves and (L). -/
inductive Single : F → F → Prop where
  | refl (x) : Single x x
  | symm {x y} : Single x y → Single y x
  | trans {x y z} : Single x y → Single y z → Single x z
  | prod {x y u v} : Single x y → Single u v → Single (x ⋏ u) (y ⋏ v)
  | underNeg {x y} : Single x y → Single (neg x) (neg y)
  | underEx {x y} : Single x y → Single (ex x) (ex y)
  | assoc (x y z) : Single ((x ⋏ y) ⋏ z) (x ⋏ (y ⋏ z))
  | comm (x y) : Single (x ⋏ y) (y ⋏ x)
  | one (x) : Single (unit ⋏ x) x
  | pull (x y) : Single (ex (wk x ⋏ y)) (x ⋏ ex y)
  | diagonal (a) : Single (eqv a a) unit
  | swap (a b) : Single (eqv a b) (eqv b a)
  | law (x Y : F) (a b : Nat) : Single x (singleRhs x Y a b)

instance : Trans Single Single Single := ⟨Single.trans⟩
local infix:45 " ≃ₗ " => Single

namespace Single

private abbrev zero := neg unit
private abbrev f (x : F) := neg (neg x)
private abbrev d := f unit
private abbrev t := ex unit

theorem rightUnit (x) : (x ⋏ unit) ≃ₗ x :=
  (comm ..).trans (one _)

private theorem swapLast (x y z) : ((x ⋏ y) ⋏ z) ≃ₗ ((x ⋏ z) ⋏ y) :=
  (assoc ..).trans ((prod (refl x) (comm ..)).trans (assoc ..).symm)

/-- Identify the object variables and let Y ignore its two arguments.
The vacuous binder leaves a factor t, retained until exUnit. -/
private theorem base (x y : F) :
    x ≃ₗ ((t ⋏ f x) ⋏ neg (y ⋏ neg (x ⋏ y))) := by
  have h := law x (wk (wk y)) 0 0
  have e : (push 0 (push 0 id)) ∘ (Nat.succ ∘ Nat.succ) = id := rfl
  have g : push 1 (push 0 Nat.succ) ∘ (Nat.succ ∘ Nat.succ) = Nat.succ := rfl
  simp only [singleRhs, diag, fresh, wk, ren_ren, e, g, ren_id] at h
  have a := (prod (diagonal 1) (refl (wk y))).trans (one _)
  let z := neg (y ⋏ neg (x ⋏ y))
  calc
    x ≃ₗ ex (wk (f x ⋏ z)) :=
      h.trans (underEx (prod (refl _) (underNeg (prod a (refl _)))))
    _ ≃ₗ ex (wk (f x ⋏ z) ⋏ unit) := underEx (rightUnit _).symm
    _ ≃ₗ (f x ⋏ z) ⋏ t := pull _ _
    _ ≃ₗ t ⋏ f x ⋏ z := comm ..
    _ ≃ₗ (t ⋏ f x) ⋏ z := (assoc ..).symm

private theorem square (x : F) : x ≃ₗ ((t ⋏ f x) ⋏ f x) :=
  (base x unit).trans
    (prod (refl _) (underNeg ((one _).trans (underNeg (rightUnit _)))))

/-- Cancellation of an outer negation is a derived rule. -/
theorem cancelNeg {x y : F} (h : neg x ≃ₗ neg y) : x ≃ₗ y :=
  (square x).trans
    ((prod (prod (refl t) (underNeg h)) (underNeg h)).trans (square y).symm)

theorem contradiction (y : F) : (y ⋏ neg y) ≃ₗ neg unit := by
  have h : unit ≃ₗ ((t ⋏ d) ⋏ neg (y ⋏ neg y)) :=
    (base unit y).trans (prod (refl _) (underNeg (prod (refl _) (underNeg (one _)))))
  let z := neg (y ⋏ neg y)
  apply cancelNeg
  calc
    z ≃ₗ unit ⋏ z := (one _).symm
    _ ≃ₗ ((t ⋏ d) ⋏ d) ⋏ z := prod (square unit) (refl _)
    _ ≃ₗ ((t ⋏ d) ⋏ z) ⋏ d := swapLast ..
    _ ≃ₗ unit ⋏ d := prod h.symm (refl _)
    _ ≃ₗ d := one _

private theorem doubleUnit : d ≃ₗ unit := by
  have hz : (d ⋏ zero) ≃ₗ zero := (comm ..).trans (contradiction zero)
  apply cancelNeg
  calc
    neg d ≃ₗ unit ⋏ neg d := (one _).symm
    _ ≃ₗ ((t ⋏ d) ⋏ d) ⋏ neg d := prod (square unit) (refl _)
    _ ≃ₗ (t ⋏ d) ⋏ d ⋏ neg d := assoc ..
    _ ≃ₗ (t ⋏ d) ⋏ zero := prod (refl _) (contradiction d)
    _ ≃ₗ (t ⋏ d) ⋏ d ⋏ zero := prod (refl _) hz.symm
    _ ≃ₗ ((t ⋏ d) ⋏ d) ⋏ zero := (assoc ..).symm
    _ ≃ₗ unit ⋏ zero := prod (square unit).symm (refl _)
    _ ≃ₗ zero := one _

theorem exUnit : ex unit ≃ₗ unit :=
  calc
    t ≃ₗ t ⋏ unit := (rightUnit _).symm
    _ ≃ₗ (t ⋏ unit) ⋏ unit := (rightUnit _).symm
    _ ≃ₗ (t ⋏ d) ⋏ d := prod (prod (refl _) doubleUnit.symm) doubleUnit.symm
    _ ≃ₗ unit := (square unit).symm

private theorem removeT (x : F) : (t ⋏ x) ≃ₗ x :=
  (prod exUnit (refl x)).trans (one _)

private theorem square' (x : F) : x ≃ₗ (f x ⋏ f x) :=
  (square x).trans (prod (removeT _) (refl _))

theorem an (x : F) : (neg unit ⋏ x) ≃ₗ neg unit := by
  have h : (zero ⋏ f x) ≃ₗ zero :=
    calc
      _ ≃ₗ (neg x ⋏ f x) ⋏ f x := prod (contradiction (neg x)).symm (refl _)
      _ ≃ₗ neg x ⋏ f x ⋏ f x := assoc ..
      _ ≃ₗ neg x ⋏ x := prod (refl _) (square' x).symm
      _ ≃ₗ x ⋏ neg x := comm ..
      _ ≃ₗ zero := contradiction _
  calc
    _ ≃ₗ zero ⋏ f x ⋏ f x := prod (refl _) (square' x)
    _ ≃ₗ (zero ⋏ f x) ⋏ f x := (assoc ..).symm
    _ ≃ₗ zero ⋏ f x := prod h (refl _)
    _ ≃ₗ zero := h

theorem dn (x : F) : neg (neg x) ≃ₗ x := by
  apply symm
  calc
    x ≃ₗ (t ⋏ f x) ⋏ neg (zero ⋏ neg (x ⋏ zero)) := base _ _
    _ ≃ₗ f x ⋏ d := prod (removeT _) (underNeg (an _))
    _ ≃ₗ f x ⋏ unit := prod (refl _) doubleUnit
    _ ≃ₗ f x := rightUnit _

private theorem fromZero {x y : F} (h : (x ⋏ y) ≃ₗ zero) : x ≃ₗ (x ⋏ neg y) :=
  calc
    x ≃ₗ (t ⋏ f x) ⋏ neg (y ⋏ neg (x ⋏ y)) := base _ _
    _ ≃ₗ x ⋏ neg (y ⋏ d) :=
      prod ((removeT _).trans (dn _)) (underNeg (prod (refl _) (underNeg h)))
    _ ≃ₗ x ⋏ neg y :=
      prod (refl _) (underNeg ((prod (refl _) doubleUnit).trans (rightUnit _)))

theorem dt (x y : F) : (x ⋏ neg (x ⋏ y)) ≃ₗ (x ⋏ neg y) := by
  have hp : ((x ⋏ neg (x ⋏ y)) ⋏ y) ≃ₗ zero :=
    (swapLast ..).trans (contradiction _)
  have hq : ((x ⋏ neg y) ⋏ x ⋏ y) ≃ₗ zero :=
    calc
      _ ≃ₗ ((x ⋏ neg y) ⋏ x) ⋏ y := (assoc ..).symm
      _ ≃ₗ ((x ⋏ x) ⋏ neg y) ⋏ y := prod (swapLast ..) (refl _)
      _ ≃ₗ ((x ⋏ x) ⋏ y) ⋏ neg y := swapLast ..
      _ ≃ₗ (x ⋏ x) ⋏ y ⋏ neg y := assoc ..
      _ ≃ₗ (x ⋏ x) ⋏ zero := prod (refl _) (contradiction _)
      _ ≃ₗ zero ⋏ x ⋏ x := comm ..
      _ ≃ₗ zero := an _
  exact (fromZero hp).trans ((swapLast ..).trans (fromZero hq).symm)

theorem P (x y : F) : (x ⋏ neg (x ⋏ neg y)) ≃ₗ (x ⋏ y) :=
  (dt x (neg y)).trans (prod (refl _) (dn _))

theorem Q (Y : F) (a b : Nat) :
    ex (neg (wk (eqv a b ⋏ diag Y a) ⋏ neg (fresh Y b))) ≃ₗ unit := by
  apply symm
  have h := law unit Y a b
  exact h.trans (underEx ((prod doubleUnit
    (underNeg (prod (refl _) (underNeg (one _))))).trans (one _)))

/-- Replace each use of either auxiliary equation by its derivation. -/
theorem includesD {x y : F} (h : D x y) : x ≃ₗ y := by
  induction h with
  | refl x => exact refl x
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | prod _ _ ih jh => exact prod ih jh
  | underNeg _ ih => exact underNeg ih
  | underEx _ ih => exact underEx ih
  | assoc x y z => exact assoc x y z
  | comm x y => exact comm x y
  | one x => exact one x
  | pull x y => exact pull x y
  | diagonal a => exact diagonal a
  | swap a b => exact swap a b
  | P x y => exact P x y
  | Q Y a b => exact Q Y a b

theorem sub (X : F) (a b : Nat) :
    (eqv a b ⋏ atVar X a) ≃ₗ (eqv a b ⋏ atVar X b) :=
  includesD (D.sub X a b)

theorem ei (X : F) (a : Nat) : (atVar X a ⋏ ex X) ≃ₗ atVar X a :=
  includesD (D.ei X a)

/-- All instances of the five laws, allowing arbitrary fixed parameters. -/
def Five : Prop :=
  (∀ x, neg (neg x) ≃ₗ x) ∧
  (∀ x y, (x ⋏ neg (x ⋏ y)) ≃ₗ (x ⋏ neg y)) ∧
  (∀ x, (neg unit ⋏ x) ≃ₗ neg unit) ∧
  (∀ X a b, (eqv a b ⋏ atVar X a) ≃ₗ (eqv a b ⋏ atVar X b)) ∧
  (∀ X a, (atVar X a ⋏ ex X) ≃ₗ atVar X a)

theorem five : Five := ⟨dn, dt, an, sub, ei⟩

end Single
end HartBasis
