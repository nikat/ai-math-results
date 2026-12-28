import DualColoring.Main

/-! Specialization to a field of characteristic two and a distinct sampling list. -/
namespace DualColoring

open Lean.Grind Lean.Grind.Semiring Sieve

section
variable {F : Type} [Field F]

def point (values : List F) (i : Nat) : F := values[i]?.getD 0

theorem point_injective {values : List F} (nd : values.Nodup)
    {n : Nat} (bound : n ≤ values.length) :
    ∀ i, i < n → ∀ j, j < n → point values i = point values j → i = j := by
  intro i hi j hj eq
  have hi' := Nat.lt_of_lt_of_le hi bound
  have hj' := Nat.lt_of_lt_of_le hj bound
  simp only [point, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj',
    Option.getD_some] at eq
  have h := List.pairwise_iff_getElem.mp nd
  by_cases he : i = j
  · exact he
  · by_cases lt : i < j
    · exact False.elim (h i j hi' hj' lt eq)
    · exact False.elim (h j i hj' hi' (by omega) eq.symm)

theorem field_laws (ct : ∀ x : F, x + x = 0) : Detection.Laws F where
  add_zero := Semiring.add_zero
  add_assoc := Semiring.add_assoc
  add_left_comm := by intros; grind
  mul_add := Semiring.left_distrib
  mul_zero := Semiring.mul_zero
  add_cancel := by
    intro x y z h
    have e := congrArg (fun w => w + z) h
    simpa only [Semiring.add_assoc, ct, Semiring.add_zero] using e
  mul_cancel := by
    intro z nz x y h
    have e := congrArg (fun w => w * z⁻¹) h
    simpa only [Semiring.mul_assoc, Field.mul_inv_cancel nz, Semiring.mul_one] using e

/-- The field laws, nonzero coefficients and all label separation conditions
are derived from the field, characteristic and the list used for sampling.
Realizing Setup and implementing its operations remain separate obligations. -/
theorem over_field [DecidableEq F]
    (G : Graph) {V : List Nat} {k : Nat} (nd : V.Nodup) (le : k ≤ V.length)
    (ct : ∀ x : F, x + x = 0)
    (values : List F) (distinct : values.Nodup) (size : 128 * (V.length+1) ≤ values.length) :
    ∃ (W : List Nat) (t : Nat), W ⊆ V ∧ W.Nodup ∧ W.length ≤ V.length ∧
      t = W.length - (V.length - k) ∧ t ≤ k ∧
      (∀ i, i < W.length → (G.relabel W).complement.degree (List.range W.length) i < t) ∧
      (0 < t → Cost.storage V.length W.length t ≤ V.length^2 + 26 * V.length * 2^k) ∧
      ∀ (A I : Type) [CommSemiring A] [DecidableEq I]
        (D : Setup (G.relabel W) W.length t (point values) A I),
      let samples := values.length ^ (names W.length).length
      (∀ f, Cost.search D.pres t (D.jobs f) ≤ 49 * V.length * k^4 * 2^k) ∧
      (¬ G.Colorable V (V.length - k) → ∀ xs ys, (xs ++ ys).Perm (names W.length) →
        D.hits values xs ys = 0) ∧
      (G.Colorable V (V.length - k) → ∃ xs ys, (xs ++ ys).Perm (names W.length) ∧
        128 * (samples - D.hits values xs ys) < samples) := by
  have nz : ∀ x y : F, x ≠ 0 → y ≠ 0 → x * y ≠ 0 := by
    intro x y hx hy h
    exact (Field.of_mul_eq_zero h).elim hx hy
  exact conditional_main G nd le (field_laws ct) ct (Ne.symm Field.zero_ne_one) nz
    (point values) (point_injective distinct (by omega)) values distinct size

end
end DualColoring
