import HartBasis.Schema
import HartBasis.SingleUpper

/-!
The same law that is measured for the lower bound also supplies every
instance used in the upper bound. The two formula slots of (L) have
arities zero and two. The two object parameters have indices 0 and 1.
-/
namespace HartBasis.Schema

def candidate : Law :=
  (F.atom 0 [], singleRhs (F.atom 0 []) (F.atom 1 [0, 1]) 0 1)

theorem candidateValid : Valid candidate := by
  intro U R s
  change R 0 [] ↔ true = true ∧ ∃ u, ¬¬R 0 [] ∧
    ¬(((true = true → s 0 = s 1) ∧ R 1 [s 0, s 0]) ∧ ¬(R 0 [] ∧ R 1 [s 1, u]))
  simp only [eq_self, true_and, true_implies]
  exact soundL (R 0 []) (fun i j => R 1 [i, j]) (s 0) (s 1)

/-- The uniform assignment uses x for the nullary slot and Y for the
binary slot. Its fixed parameters are shifted under the binder in (L). -/
theorem candidateInstance (x Y : F) (a b : Nat) :
    Derives [candidate] x (singleRhs x Y a b) := by
  have h := Derives.law (L := [candidate]) candidate (by simp)
    (cons x (cons Y (fun _ => F.unit))) (push a (push b id))
  change Derives [candidate] (ren id x)
    (F.ex (F.meet (F.neg (F.neg (wk x)))
      (F.neg (F.meet (F.meet (F.eqv (a+1) (b+1))
        (ren (push (a+1) (push (a+1) Nat.succ)) Y))
        (F.neg (F.meet (wk x) (fresh Y b))))))) at h
  have e : push (a+1) (push (a+1) Nat.succ) = Nat.succ ∘ push a (push a id) := by
    funext i
    cases i with
    | zero => rfl
    | succ n => cases n <;> rfl
  rw [ren_id, e, ← ren_ren] at h
  exact h

/-- Each step in the specialized relation is an instance or structural
step of the common calculus. -/
theorem fromSingle {x y : F} (h : Single x y) : Derives [candidate] x y := by
  induction h with
  | refl x => exact .refl x
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh
  | prod _ _ ih jh => exact .prod ih jh
  | underNeg _ ih => exact .underNeg ih
  | underEx _ ih => exact .underEx ih
  | assoc x y z => exact .assoc x y z
  | comm x y => exact .comm x y
  | one x => exact .one x
  | pull x y => exact .pull x y
  | diagonal a => exact .diagonal a
  | swap a b => exact .swap a b
  | law x Y a b => exact candidateInstance x Y a b

theorem candidateBasis : Basis [candidate] := by
  constructor
  · intro l hl
    obtain rfl := List.mem_singleton.mp hl
    exact candidateValid
  · exact ⟨fun x => fromSingle (Single.dn x), fun x y => fromSingle (Single.dt x y),
      fun x => fromSingle (Single.an x), fun X a b => fromSingle (Single.sub X a b),
      fun X a => fromSingle (Single.ei X a)⟩

end HartBasis.Schema
