import HeapBounds.FrequencyLaw

/-! Move tests on ready codes into the evaluator. Case analysis
in the proofs then has no cost during normalization of a closed draw. -/
namespace HeapBounds.Truncation.Concrete.Count.Finite
open Boundary Exact
noncomputable section

def branch {S : Type} (p : Prop) [Decidable p] {x y : Dist S}
    (a : Exact x) (b : Exact y) : Exact (if p then x else y) where
  run f := if p then a.run f else b.run f
  ok f := by
    by_cases hp : p
    · rw [ite_eq_left hp,ite_eq_left hp,a.ok]
    · rw [ite_eq_right hp,ite_eq_right hp,b.ok]
  exchange e f := by
    by_cases hp : p
    · rw [ite_eq_left hp]
      exact a.exchange e f
    · rw [ite_eq_right hp]
      exact b.exchange e f

def orient (j k : ℕ) : Exact (orientation j k) :=
  let v : seven.Directed := .d (sevenOf j) (sevenOf k)
  branch (j = 2) (sideU held (.inl v) true) (sideU v (.inl held) (j == 3))

def outputs (c : ℕ) : Exact (heldOutput c) :=
  let i := c%25/5
  let j := c%5
  mix 14 29 (by decide) (by decide) (sideT (code c))
    (branch (c = 18) (sideU held (code c) true)
      (branch (c < 25) (fair (orient i j) (orient j i)) (orient i j)))

def outputLaw : ∀ t, Exact (output t)
  | .held c => outputs c
  | .mixed => pair 13 18
  | .same => pair 13 13

def all31 : Exact law31 := tokens.bind outputLaw

end
end HeapBounds.Truncation.Concrete.Count.Finite
