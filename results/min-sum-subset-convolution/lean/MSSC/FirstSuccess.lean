import Std

/-!
Deterministic search with a proof of eventual success. The executable
loop keeps only the current natural number. The existence proof is used
to establish accessibility at zero and provides no runtime cutoff.
-/
namespace MSSC.Kron

universe u
variable {α : Type u}

/-- A search that fails at i continues at i+1. -/
private def Step (trial : Nat → Option α) (j i : Nat) : Prop :=
  j = i+1 ∧ trial i = none

private theorem accessible (trial : Nat → Option α) (i d : Nat) (v : α)
    (hit : trial (i+d) = some v) : Acc (Step trial) i := by
  induction d generalizing i with
  | zero =>
    constructor
    rintro _ ⟨_,miss⟩
    exact False.elim (Option.some_ne_none _ (hit.symm.trans miss))
  | succ d ih =>
    constructor
    rintro _ ⟨rfl,_⟩
    apply ih (i+1)
    rw [Nat.succ_add]
    exact hit

/-- An index and its value, certified to be the first successful trial. -/
structure FirstSuccess (trial : Nat → Option α) where
  index : Nat
  value : α
  hit : trial index = some value
  before : ∀ j, j < index → trial j = none

/-- Recursion on accessibility consumes a step only after a failure.
The motive carries the certificate that every preceding trial failed. -/
def firstSuccess (trial : Nat → Option α) (h : ∃ n v, trial n = some v) :
    FirstSuccess trial :=
  let start : Acc (Step trial) 0 := by
    obtain ⟨n,v,hit⟩ := h
    apply accessible trial 0 n v
    rw [Nat.zero_add]
    exact hit
  Acc.rec (motive := fun i _ => (∀ j, j < i → trial j = none) → FirstSuccess trial)
    (fun i _ next before =>
      match e : trial i with
      | some v => ⟨i,v,e,before⟩
      | none => next (i+1) ⟨rfl,e⟩ (by
          intro j hj
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
          · exact e
          · exact before j lt))
    start (fun _ lt => False.elim (Nat.not_lt_zero _ lt))

def findFirst (trial : Nat → Option α) (h : ∃ n v, trial n = some v) : α :=
  (firstSuccess trial h).value

theorem findFirst_spec (trial : Nat → Option α) (h : ∃ n v, trial n = some v) :
    ∃ n, trial n = some (findFirst trial h) ∧ ∀ j, j < n → trial j = none :=
  ⟨(firstSuccess trial h).index, (firstSuccess trial h).hit, (firstSuccess trial h).before⟩

/-- The number of trials includes the final successful one. -/
def trialCount (trial : Nat → Option α) (h : ∃ n v, trial n = some v) : Nat :=
  (firstSuccess trial h).index + 1

theorem trialCount_spec (trial : Nat → Option α) (h : ∃ n v, trial n = some v) :
    ∃ n, trialCount trial h = n+1 ∧ trial n = some (findFirst trial h) ∧
      ∀ j, j < n → trial j = none :=
  ⟨(firstSuccess trial h).index, rfl, (firstSuccess trial h).hit, (firstSuccess trial h).before⟩

theorem trialCount_le (trial : Nat → Option α) (h : ∃ n v, trial n = some v)
    {i : Nat} {v : α} (hit : trial i = some v) : trialCount trial h ≤ i+1 := by
  apply Nat.succ_le_succ
  exact Nat.le_of_not_gt fun lt =>
    Option.some_ne_none v (hit.symm.trans ((firstSuccess trial h).before i lt))

-- The termination witness is later than the first successful index.
#guard findFirst (fun i => if 5 ≤ i then some (2*i) else none) ⟨100,200,rfl⟩ == 10
#guard trialCount (fun i => if 5 ≤ i then some (2*i) else none) ⟨100,200,rfl⟩ == 6

end MSSC.Kron
