import Std

/-!
A syntactic reduction to Hart's five laws. A formula has an unbounded supply
of free slots. Under a binder slot 0 is bound, and outer slots move up by 1.
An abstraction is an ordinary formula whose first one or two slots are
reserved for arguments. All remaining slots are arbitrary fixed parameters.
-/
namespace HartBasis

inductive F where
  | unit
  | atom (symbol : Nat) (args : List Nat)
  | eqv (i j : Nat)
  | meet (x y : F)
  | neg (x : F)
  | ex (x : F)
  deriving Repr, DecidableEq

open F
local infixr:65 " ⋏ " => F.meet

def push (a : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => a
  | n + 1 => f n

def liftRen (f : Nat → Nat) := push 0 (Nat.succ ∘ f)

def ren (f : Nat → Nat) : F → F
  | unit => unit
  | atom r args => atom r (args.map f)
  | eqv i j => eqv (f i) (f j)
  | meet x y => meet (ren f x) (ren f y)
  | neg x => neg (ren f x)
  | ex x => ex (ren (liftRen f) x)

@[simp] theorem ren_id (x : F) : ren id x = x := by
  have h : liftRen id = id := by funext i; cases i <;> rfl
  induction x <;> simp_all [ren]

theorem ren_ren (f g : Nat → Nat) (x : F) :
    ren f (ren g x) = ren (f ∘ g) x := by
  have lift_comp (a b : Nat → Nat) :
      liftRen a ∘ liftRen b = liftRen (a ∘ b) := by
    funext i; cases i <;> rfl
  induction x generalizing f g <;> simp_all [ren, List.map_map]

def wk := ren Nat.succ
def atVar (X : F) (a : Nat) := ren (push a id) X
def diag (X : F) (a : Nat) := ren (push a (push a id)) X
def fresh (X : F) (b : Nat) := ren (push (b + 1) (push 0 Nat.succ)) X

/-- We need only a subset of Hart's structural rules. In particular there is
no idempotence, vacuous quantification or substitution of equals here. -/
inductive D : F → F → Prop where
  | refl (x) : D x x
  | symm {x y} : D x y → D y x
  | trans {x y z} : D x y → D y z → D x z
  | prod {x y u v} : D x y → D u v → D (x ⋏ u) (y ⋏ v)
  | underNeg {x y} : D x y → D (neg x) (neg y)
  | underEx {x y} : D x y → D (ex x) (ex y)
  | assoc (x y z) : D ((x ⋏ y) ⋏ z) (x ⋏ (y ⋏ z))
  | comm (x y) : D (x ⋏ y) (y ⋏ x)
  | one (x) : D (unit ⋏ x) x
  | pull (x y) : D (ex (wk x ⋏ y)) (x ⋏ ex y)
  | diagonal (a) : D (eqv a a) unit
  | swap (a b) : D (eqv a b) (eqv b a)
  | P (x y) : D (x ⋏ neg (x ⋏ neg y)) (x ⋏ y)
  | Q (X : F) (a b : Nat) :
      D (ex (neg (wk (eqv a b ⋏ diag X a) ⋏ neg (fresh X b)))) unit

instance : Trans D D D := ⟨D.trans⟩
local infix:45 " ≃ₕ " => D

namespace D

theorem rightUnit (x) : (x ⋏ unit) ≃ₕ x :=
  (comm ..).trans (one _)

theorem dn (x) : neg (neg x) ≃ₕ x :=
  calc
    neg (neg x) ≃ₕ neg (unit ⋏ neg x) := underNeg (one _).symm
    _ ≃ₕ unit ⋏ neg (unit ⋏ neg x) := (one _).symm
    _ ≃ₕ unit ⋏ x := P _ _
    _ ≃ₕ x := one _

theorem dt (x y) : (x ⋏ neg (x ⋏ y)) ≃ₕ (x ⋏ neg y) :=
  (prod (refl x) (underNeg (prod (refl x) (dn y).symm))).trans (P x (neg y))

/-- Q instantiated by a binary abstraction ignoring both slots. -/
theorem constantQ (x : F) : ex (wk (neg (x ⋏ neg x))) ≃ₕ unit := by
  have h := Q (wk (wk x)) 0 0
  have e : (push 0 (push 0 id)) ∘ (Nat.succ ∘ Nat.succ) = id := rfl
  have f : push 1 (push 0 Nat.succ) ∘ (Nat.succ ∘ Nat.succ) = Nat.succ := rfl
  simp only [diag, fresh, wk, ren_ren, e, f, ren_id] at h
  change ex (neg ((eqv 1 1 ⋏ wk x) ⋏ neg (wk x))) ≃ₕ unit at h
  have a := (prod (diagonal 1) (refl (wk x))).trans (one _)
  exact (underEx (underNeg (prod a.symm (refl (neg (wk x)))))).trans h

theorem exUnit : ex unit ≃ₕ unit := by
  have h : neg (unit ⋏ neg unit) ≃ₕ unit :=
    (underNeg (one _)).trans (dn _)
  exact (underEx h.symm).trans (constantQ unit)

theorem vacuous (x : F) : ex (wk x) ≃ₕ x :=
  calc
    ex (wk x) ≃ₕ ex (wk x ⋏ unit) := underEx (rightUnit _).symm
    _ ≃ₕ x ⋏ ex unit := pull _ _
    _ ≃ₕ x ⋏ unit := prod (refl _) exUnit
    _ ≃ₕ x := rightUnit _

theorem contradiction (x : F) : (x ⋏ neg x) ≃ₕ neg unit :=
  (dn _).symm.trans (underNeg ((vacuous _).symm.trans (constantQ x)))

theorem an (x : F) : (neg unit ⋏ x) ≃ₕ neg unit :=
  calc
    (neg unit ⋏ x) ≃ₕ x ⋏ neg unit := comm _ _
    _ ≃ₕ x ⋏ neg (x ⋏ unit) := (dt x unit).symm
    _ ≃ₕ x ⋏ neg x := prod (refl x) (underNeg (rightUnit _))
    _ ≃ₕ neg unit := contradiction _

theorem bridge (A B : F) (h : ex (neg (wk A ⋏ neg B)) ≃ₕ unit) :
    A ≃ₕ (A ⋏ ex B) :=
  calc
    A ≃ₕ A ⋏ unit := (rightUnit _).symm
    _ ≃ₕ A ⋏ ex (neg (wk A ⋏ neg B)) := prod (refl A) h.symm
    _ ≃ₕ ex (wk A ⋏ neg (wk A ⋏ neg B)) := (pull ..).symm
    _ ≃ₕ ex (wk A ⋏ B) := underEx (P _ _)
    _ ≃ₕ A ⋏ ex B := pull _ _

theorem both (X : F) (a b : Nat) :
    (eqv a b ⋏ diag X a) ≃ₕ ((eqv a b ⋏ diag X a) ⋏ ex (fresh X b)) :=
  bridge _ _ (Q X a b)

theorem ei (X : F) (a : Nat) : (atVar X a ⋏ ex X) ≃ₕ atVar X a := by
  have h := both (wk X) a a
  have u : push a (push a id) ∘ Nat.succ = push a id := rfl
  have v : push (a+1) (push 0 Nat.succ) ∘ Nat.succ = id := by
    funext n; cases n <;> rfl
  simp only [diag, fresh, wk, ren_ren, u, v, ren_id] at h
  have e := (prod (diagonal a) (refl (atVar X a))).trans (one _)
  exact (prod e.symm (refl (ex X))).trans (h.symm.trans e)

def firstSlot := push 0 (fun n => n + 2)

theorem addEqual (X : F) (a b : Nat) :
    (eqv a b ⋏ atVar X a) ≃ₕ ((eqv a b ⋏ atVar X a) ⋏ atVar X b) := by
  have h := both (ren firstSlot X) a b
  have u : push a (push a id) ∘ firstSlot = push a id := by
    funext n; cases n <;> rfl
  have v : push (b+1) (push 0 Nat.succ) ∘ firstSlot = Nat.succ ∘ push b id := by
    funext n; cases n <;> rfl
  simp only [diag, fresh, ren_ren, u, v] at h
  have e := vacuous (atVar X b)
  simp only [wk, atVar, ren_ren] at e
  exact h.trans (prod (refl _) e)

theorem sub (X : F) (a b : Nat) :
    (eqv a b ⋏ atVar X a) ≃ₕ (eqv a b ⋏ atVar X b) :=
  calc
    _ ≃ₕ ((eqv a b ⋏ atVar X a) ⋏ atVar X b) := addEqual X a b
    _ ≃ₕ eqv a b ⋏ (atVar X a ⋏ atVar X b) := assoc ..
    _ ≃ₕ eqv b a ⋏ (atVar X b ⋏ atVar X a) := prod (swap ..) (comm ..)
    _ ≃ₕ ((eqv b a ⋏ atVar X b) ⋏ atVar X a) := (assoc ..).symm
    _ ≃ₕ eqv b a ⋏ atVar X b := (addEqual X b a).symm
    _ ≃ₕ eqv a b ⋏ atVar X b := prod (swap ..) (refl _)

end D
end HartBasis
