import ClockSpectra.Defs

/-!
# Membership for a finitely described mask

The input gives a finite initial segment followed by a nonempty repeating
block. Neither part needs to be shortest. Once a table's class is known,
one recurrence test over the initial segment and one period suffices.
-/

namespace ClockSpectra

/-- A finite description in chronological order. -/
structure MaskInput where
  initial : List Bool
  period : List Bool
  nonempty : period ≠ []

namespace MaskInput

theorem period_pos (x : MaskInput) : 0 < x.period.length :=
  List.length_pos_iff.mpr x.nonempty

/-- Lookup stays in bounds even when a recurrence asks for later bits. -/
def stream (x : MaskInput) : Mask := fun n =>
  if h : n < x.initial.length then x.initial[n]
  else x.period[(n - x.initial.length) % x.period.length]'(Nat.mod_lt _ x.period_pos)

theorem periodic (x : MaskInput) {n : Nat} (h : x.initial.length ≤ n) :
    x.stream (n + x.period.length) = x.stream n := by
  have hn : ¬ n < x.initial.length := by omega
  have hm : ¬ n + x.period.length < x.initial.length := by omega
  simp only [stream,dite_eq_right hn,dite_eq_right hm]
  apply getElem_congr rfl
  rw [show n + x.period.length - x.initial.length =
    n - x.initial.length + x.period.length by omega, Nat.add_mod_right]

/-- The coefficients of q(S)m in the seven rows of the classification table. -/
def residual : Label → Mask → Mask
  | .I, m => m
  | .II, m => fun n => m (n+1)
  | .III, m => fun n => m (n+2)
  | .IV, m => fun n => m (n+2) ^^ m (n+1)
  | .V, m => fun n => m (n+3)
  | .VI, m => fun n => m (n+3) ^^ m (n+2)
  | .VII, m => fun n => m (n+3) ^^ m (n+1)

theorem residual_zero_iff (c : Label) (m : Mask) :
    (∀ n, residual c m n = false) ↔ space c m := by
  have hx : ∀ a b : Bool, (a ^^ b) = false ↔ a = b := by decide
  cases c <;> simp only [residual,space,hx]

theorem residual_periodic (x : MaskInput) (c : Label) {n : Nat}
    (h : x.initial.length ≤ n) :
    residual c x.stream (n + x.period.length) = residual c x.stream n := by
  have eq (j : Nat) : x.stream (n + x.period.length + j) = x.stream (n + j) := by
    rw [Nat.add_right_comm]
    exact x.periodic (by omega)
  cases c <;> simp only [residual, eq, x.periodic h]

/-- Test the first |initial| + |period| coefficients of q(S)m. -/
def contains (c : Label) (x : MaskInput) : Bool :=
  (List.range (x.initial.length + x.period.length)).all
    (fun n => !(residual c x.stream n))

theorem contains_iff (c : Label) (x : MaskInput) :
    contains c x = true ↔ space c x.stream := by
  rw [← residual_zero_iff]
  simp only [contains, List.all_eq_true, List.mem_range, Bool.not_eq_true']
  constructor
  · intro ok n
    have hp := x.period_pos
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases h : n < x.initial.length + x.period.length
      · exact ok n h
      · let k := n - x.period.length
        have hk : x.initial.length ≤ k := by unfold k; omega
        have lt : k < n := by unfold k; omega
        have e : k + x.period.length = n := by unfold k; omega
        exact e ▸ (x.residual_periodic c hk).trans (ih k lt)
  · exact fun h n _ => h n

/-- The class must be supplied with its exactness proof. This lemma
does not assume a classification algorithm for arbitrary tables. -/
theorem contains_iff_spectrum {α : Type} {P : Table α} {c : Label}
    (hc : HasClass P c) (x : MaskInput) :
    contains c x = true ↔ spectrum P x.stream :=
  (contains_iff c x).trans (hc x.stream).symm

end MaskInput
end ClockSpectra
