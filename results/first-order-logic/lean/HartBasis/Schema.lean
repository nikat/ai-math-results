import HartBasis

/-!
A common rewrite relation for finite families of equations. Variable names are
de Bruijn slots as in Derivation.lean. A schema atom denotes a formula with
the indicated argument slots followed by an arbitrary environment. The
remaining free variables of the schema itself are parameters. Abstractions
are instantiated simultaneously, without capture.
-/
namespace HartBasis.Schema

open F
local infixr:65 " ⋏ " => F.meet
abbrev Law := F × F
abbrev Family := List Law

def cons {U : Type} (a : U) (s : Nat → U) : Nat → U
  | 0 => a
  | i+1 => s i

def extend {U : Type} (xs : List U) (s : Nat → U) := xs.foldr cons s

/-- f maps the schema's variables. g relocates the extra free parameters
of the supplied bodies under newly entered binders. -/
def plug (B : Nat → F) (f g : Nat → Nat) : F → F
  | .unit => unit
  | .atom r xs => ren (extend (xs.map f) g) (B r)
  | .eqv i j => eqv (f i) (f j)
  | .meet x y => plug B f g x ⋏ plug B f g y
  | .neg x => neg (plug B f g x)
  | .ex x => ex (plug B (liftRen f) (Nat.succ ∘ g) x)

def exchange : Nat → Nat
  | 0 => 1
  | 1 => 0
  | i+2 => i+2

/-- S1 (monoid), S2 (implicit in the representation), S3 (scope
and exchange), S4 (equality networks), and just the supplied laws. -/
inductive Derives (L : Family) : F → F → Prop where
  | refl (x) : Derives L x x
  | symm {x y} : Derives L x y → Derives L y x
  | trans {x y z} : Derives L x y → Derives L y z → Derives L x z
  | prod {x y u v} : Derives L x y → Derives L u v → Derives L (x ⋏ u) (y ⋏ v)
  | underNeg {x y} : Derives L x y → Derives L (neg x) (neg y)
  | underEx {x y} : Derives L x y → Derives L (ex x) (ex y)
  | assoc (x y z) : Derives L ((x ⋏ y) ⋏ z) (x ⋏ (y ⋏ z))
  | comm (x y) : Derives L (x ⋏ y) (y ⋏ x)
  | one (x) : Derives L (unit ⋏ x) x
  | pull (x y) : Derives L (ex (wk x ⋏ y)) (x ⋏ ex y)
  | exch (x) : Derives L (ex (ex x)) (ex (ex (ren exchange x)))
  | diagonal (a) : Derives L (eqv a a) unit
  | swap (a b) : Derives L (eqv a b) (eqv b a)
  | edge (a b c) : Derives L (eqv a b ⋏ eqv b c) (eqv a b ⋏ eqv a c)
  | dup (a b) : Derives L (eqv a b ⋏ eqv a b) (eqv a b)
  | law (p : Law) (h : p ∈ L) (B : Nat → F) (f : Nat → Nat) :
      Derives L (plug B f id p.1) (plug B f id p.2)

structure Five (L : Family) : Prop where
  dn : ∀ x, Derives L (neg (neg x)) x
  dt : ∀ x y, Derives L (x ⋏ neg (x ⋏ y)) (x ⋏ neg y)
  an : ∀ x, Derives L (neg unit ⋏ x) (neg unit)
  sub : ∀ X a b, Derives L (eqv a b ⋏ atVar X a) (eqv a b ⋏ atVar X b)
  ei : ∀ X a, Derives L (atVar X a ⋏ ex X) (atVar X a)

variable {U : Type}
abbrev Relations (U : Type) := Nat → List U → Prop

/-- Flags e and q enable genuine equality and existence respectively.
The disabled operations are total equality and constant false. -/
def eval (e q : Bool) (R : Relations U) (s : Nat → U) : F → Prop
  | .unit => True
  | .atom r xs => R r (xs.map s)
  | .eqv i j => e = true → s i = s j
  | .meet x y => eval e q R s x ∧ eval e q R s y
  | .neg x => ¬eval e q R s x
  | .ex x => q = true ∧ ∃ u, eval e q R (cons u s) x

def Holds (e q : Bool) (p : Law) : Prop :=
  ∀ (U : Type) (R : Relations U) (s : Nat → U), eval e q R s p.1 ↔ eval e q R s p.2

/-- The assignment supplies an inhabitant even for a closed formula. -/
def Valid := Holds true true

def Basis (L : Family) : Prop := (∀ p ∈ L, Valid p) ∧ Five L

end HartBasis.Schema
