import DualColoring.BoundedDecision
import DualColoring.BoundedSteps
import DualColoring.BoundedPolynomial

/-!
# End-to-end uniform RAM time

A single finite code value and one polynomial exponent precede every
input quantifier. The machine starts with the original matrix and tape.
It must actually reach the terminal state containing the solver's bit.
The probability statement concerns the result of iterating next. Neither
the block tariffs of Work nor a program-generation oracle enter the time
bound. A halted machine stutters, so observation at the budget is safe.
-/
namespace DualColoring.Uniform.Bounded
open Machine (Val Op Enc put)
open RAM

def start (c : Code true) (n k : Nat) (a : Array Bool) (xs : Vec) : State :=
  .enter c (put ((n,k),(a,xs))) []

def time (d n k : Nat) := (n+2)^d * 2^k

def output (c : Code true) (d n k : Nat) (G : Graph) (xs : List Nat) : Bool :=
  match execute n k (time d n k) (start c n k (matrix n G) xs.toArray) with
  | .ret (.num z) [] => z != 0
  | _ => false

/-- Classical one-sided decision on arbitrary simple graphs. Each trial
uses a tape of n² independent uniform field words. The exponent d and
the entire program are independent of n, k, the graph and the tape. -/
theorem uniform_ram :
    ∃ (c : Code true) (d : Nat), ∀ n : Nat,
      ∃ b : Nat, 128*(n+1) ≤ 2^b ∧ 2^b ≤ (128*(n+1))^2 ∧
      ∀ k : Nat, k ≤ n →
        (∀ (a : Array Bool) (xs : Vec),
          Within n k (start c n k a xs)
            (.ret (put (solve n k a xs).val) []) (time d n k)) ∧
        Correct (List.range (2^b)) (List.range n) k (output c d n k) := by
  obtain ⟨c,hc⟩ := fixed
  obtain ⟨d,hd⟩ := c.polynomial
  refine ⟨c,d,fun n => ?_⟩
  let S := Binary.sampleField n
  have h := Binary.sample_bounds n
  refine ⟨S.bits,?_,?_,?_⟩
  · rw [← S.order]; exact h.1
  · rw [← S.order]; exact h.2
  intro k hk
  have stop (a : Array Bool) (xs : Vec) :
      Within n k (start c n k a xs) (.ret (put (solve n k a xs).val) []) (time d n k) := by
    have h := simulate n k c (put ((n,k),(a,xs))) []
    rw [hc n k hk] at h
    exact h.mono (hd n k hk)
  have eq : output c d n k = answer n k := by
    funext G xs
    unfold output answer
    rw [(stop _ _).finish (Nat.le_refl _)]
    cases (solve n k (matrix n G) xs.toArray).val <;> rfl
  refine ⟨stop,?_⟩
  rw [eq,← S.order,← generate_order]
  exact correct hk

end DualColoring.Uniform.Bounded
