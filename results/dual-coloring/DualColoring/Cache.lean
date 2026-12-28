import DualColoring.Trial

/-!
# A single forward pass over the local roots

The mathematical recurrence may ask for several copies of the same earlier
root. Compute each completed root once and push it into the array. The
defining equation for an entry then holds simultaneously at every index.
-/
namespace DualColoring.Setup
open Lean.Grind Circuit Sieve

variable {F R I : Type} [Field F] [CommSemiring R]
  {G : Graph} {N t : Nat} {a : Nat → F} (D : Setup G N t a R I) (f : Edge → F)

def cache : Nat → Array R
  | 0 => #[]
  | v+1 =>
    let prev := cache v
    let x := if hv : v < N then
        (D.basis v hv).evaluate (D.model.y f) (fun i => prev[i]?.getD 0)
      else 0
    prev.push x

theorem cache_size (m : Nat) : (D.cache f m).size = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [cache, Array.size_push, ih]

theorem cache_at (m i : Nat) :
    (D.cache f m)[i]?.getD 0 = if i < m then D.entry f i else 0 := by
  induction m generalizing i with
  | zero => simp [cache]
  | succ m ih =>
    rw [cache, Array.getElem?_push, D.cache_size]
    by_cases h : i = m
    · subst i
      rw [if_pos rfl, Option.getD_some, if_pos (Nat.lt_succ_self _), entry]
      have he := funext ih
      rw [he]
      simp only [dite_eq_ite]
    · rw [if_neg h, ih]
      split <;> split <;> first | rfl | omega

def cachedTest : F :=
  let arr := D.cache f N
  D.model.top (activeProd (fun i => arr[i]?.getD 0) (fun _ => true) N)

theorem cachedTest_eq : D.cachedTest f = D.test f := by
  have h (m : Nat) (hm : m ≤ N) :
      activeProd (fun i => (D.cache f N)[i]?.getD 0) (fun _ => true) m =
      activeProd (D.entry f) (fun _ => true) m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [activeProd, activeProd, ih (by omega), D.cache_at, if_pos (show m < N by omega)]
  exact congrArg D.model.top (h N (Nat.le_refl N))

variable [DecidableEq F]

def cachedAccept (xs : List F) : Bool :=
  decide (D.cachedTest (tagValue (names N) [] xs []) ≠ 0)

theorem cachedAccept_eq : D.cachedAccept = D.accept := by
  funext xs
  rw [cachedAccept, accept, cachedTest_eq]

end DualColoring.Setup
