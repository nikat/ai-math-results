import DualColoring.Concrete
import DualColoring.Reindex

/-!
# The single-trial decision function

A trial takes a list of draws in the fixed order of all pairs of residual
vertices. Zero padding defines the function even on short lists. Only lists
of the specified length occur in the probability calculation.
-/
namespace DualColoring.Setup
open Lean.Grind Circuit Sieve Detection

variable {F A I : Type} [Field F] [CommSemiring A] [DecidableEq I] [DecidableEq F]
  {G : Graph} {N t : Nat} {a : Nat → F} (D : Setup G N t a A I)

def accept (xs : List F) : Bool :=
  decide (D.test (tagValue (names N) [] xs []) ≠ 0)

omit [DecidableEq I] in
theorem accepts_eq (values : List F) :
    (assignments values (names N).length).countP D.accept = D.hits values (names N) [] := by
  unfold accept
  simp [hits, trials, assignments, List.countP_map, Function.comp_def]

/-- On a negative instance every assignment yields zero. -/
theorem reject (no : ¬ ∃ w ∈ parts G.choices N (fun _ => true), Graph.gain w = t)
    (xs : List F) : D.accept xs = false := by
  have he : eligible G N t = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    exact no ⟨w,mem_eligible.mp hw⟩
  have perm : (names N ++ []).Perm (names N) := by simp
  rw [accept, D.test_eq _ _ perm, terms, he, List.map_nil]
  simp [sparseEval, Detection.total]

/-- The proof counts in witness order and then returns to the fixed order
    of pairs. The actual algorithm does not receive a witness. -/
theorem hit_bound (ct : ∀ x : F, x+x = 0)
    (inj : ∀ i, i < N → ∀ j, j < N → a i = a j → i = j)
    (values : List F) (nd : values.Nodup) (size : 128 * (N+1) ≤ values.length)
    (le : t ≤ N) (yes : ∃ w ∈ parts G.choices N (fun _ => true), Graph.gain w = t) :
    128 * (values.length ^ (names N).length -
        (assignments values (names N).length).countP D.accept) <
      values.length ^ (names N).length := by
  obtain ⟨w,hw,ht⟩ := yes
  have law := field_laws ct
  have sep := vandermonde_separation a ct law.add_cancel inj
  have mul : ∀ x y : F, x ≠ 0 → y ≠ 0 → x * y ≠ 0 :=
    fun x y hx hy h => (Field.of_mul_eq_zero h).elim hx hy
  have nz := vandermonde_ne a (Ne.symm Field.zero_ne_one) mul sep hw
  rw [D.accepts_eq, ← D.hits_canonical values (tags w) (rest N w) (split_names hw),
      D.hits_eq _ _ _ (split_names hw)]
  exact misses _ (mem_eligible.mpr ⟨hw,ht⟩) law values nd nz le size

end DualColoring.Setup
