/-!
# The production table and the ordinary small-step semantics

Each constructor carrying a Boolean counts as two distinct letters. No
transition is defined on words of length less than two. The total operation
'advance' only pads the trajectory after termination.
-/
namespace SerialTag32

inductive Letter where
  | E | R | T | X | D | L
  | sP (b : Bool) | lP (b : Bool) | wP (b : Bool) | xP (b : Bool) | dP (b : Bool)
  | sA (b : Bool) | lA (b : Bool) | a (b : Bool) | b (v : Bool)
  | xA (b : Bool) | xB (b : Bool) | dG (b : Bool) | dA (b : Bool)
  deriving DecidableEq, Repr, Inhabited

open Letter
abbrev Word := List Letter

/-- The order is the numeric encoding in SerialTag32.tsv. -/
def alphabet : Word :=
  [E,R,T,X,D,L,sP false,lP false,sA false,lA false,wP false,xP false,
   dP false,a false,b false,xA false,xB false,dG false,dA false,
   sP true,lP true,sA true,lA true,wP true,xP true,dP true,
   a true,b true,xA true,xB true,dG true,dA true]

def prod : Letter → Word
  | E => []
  | R => [R,X]
  | T => [L,X]
  | X => [E,D,E]
  | D => [R,L]
  | L => [E,T,E]
  | sP i => [lP i,E]
  | lP false => [wP false,wP true]
  | lP true => [E,wP false,wP true]
  | wP i => [sP i,xP i]
  | xP i => [dP i,dP i]
  | dP i => [lP i,lP i]
  | sA i => [lA i,E]
  | lA i => [a i,b i]
  | a i => [sA i,xA i]
  | b i => [sA i,xB i]
  | xA false => [dA true,dA false]
  | xA true => [E,dA true,dA false]
  | xB i => [dA i,dG i]
  | dG false => [E,lA false,E,lA false]
  | dG true => [lA true,lA true,E,lA true]
  | dA i => [lA i,lA (!i)]

theorem tableSpec :
    alphabet.length = 32 ∧ alphabet.Nodup ∧
    (∀ x : Letter, x ∈ alphabet ∧ (prod x).length ≤ 4) ∧
    (prod (dG false)).length = 4 := by
  refine ⟨rfl, by decide, ?_, rfl⟩
  intro x
  cases x <;> first | decide | (rename_i t; cases t <;> decide)

def step : Word → Option Word
  | x :: _ :: u => some (u ++ prod x)
  | _ => none

def advance (u : Word) : Word := (step u).getD u

def run : Nat → Word → Word
  | 0, u => u
  | n+1, u => run n (advance u)

@[simp] theorem run_zero (u : Word) : run 0 u = u := rfl
@[simp] theorem advance_pair (x y : Letter) (u : Word) :
    advance (x :: y :: u) = u ++ prod x := rfl

theorem run_add (m n : Nat) (u : Word) :
    run (m+n) u = run n (run m u) := by
  induction m generalizing u with
  | zero => simp
  | succ m ih => rw [Nat.succ_add]; exact ih (advance u)

theorem stopped_iff (u : Word) : step u = none ↔ u.length < 2 := by
  match u with
  | [] | [_] | _ :: _ :: _ => simp [step]

def marker : Word → Bool
  | L :: X :: _ => true
  | _ => false

/-- Every preterminal word performs a real deletion and lacks the marker.
The endpoint itself is deliberately unrestricted. -/
structure Quiet (n : Nat) (u v : Word) : Prop where
  finish : run n u = v
  before : ∀ i < n, step (run i u) ≠ none ∧ marker (run i u) = false

namespace Quiet

theorem zero (u : Word) : Quiet 0 u u :=
  ⟨rfl, by intro i hi; omega⟩

theorem cons {n : Nat} {x y : Letter} {u v : Word}
    (ok : marker (x :: y :: u) = false) (h : Quiet n (u ++ prod x) v) :
    Quiet (n+1) (x :: y :: u) v := by
  refine ⟨h.finish, ?_⟩
  intro i hi
  cases i with
  | zero => exact ⟨by simp [step], ok⟩
  | succ i => exact h.before i (by omega)

theorem trans {m n : Nat} {x y z : Word}
    (h : Quiet m x y) (j : Quiet n y z) : Quiet (m+n) x z := by
  refine ⟨by rw [run_add, h.finish, j.finish], ?_⟩
  intro i hi
  by_cases hn : i < m
  · exact h.before i hn
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hn)
    rw [run_add, h.finish]
    exact j.before k (by omega)

end Quiet

/-- A positive number of quiet deletions. -/
def Progress (u v : Word) : Prop := ∃ n, 0 < n ∧ Quiet n u v

theorem Progress.trans {u v w : Word} (x : Progress u v) (y : Progress v w) :
    Progress u w := by
  obtain ⟨m, hm, h⟩ := x
  obtain ⟨n, hn, j⟩ := y
  exact ⟨m+n, by omega, h.trans j⟩

end SerialTag32
