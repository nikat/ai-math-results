import DualColoring.Supply
import DualColoring.Peel
import DualColoring.Cache
import DualColoring.Table

/-!
# A concrete single trial for Dual Coloring

The decision function constructs the field, reduces the graph and evaluates
the local roots in the square-zero tower. Its only extra input is a list of
field draws in the fixed order of vertex pairs. The full sample space is
used in statements and proofs only.

The cost assertions are bounds on the explicit combinatorial budgets.
The executable definitions are reference functions, not timed RAM code.
-/
namespace DualColoring

open Lean.Grind Sieve Binary Detection

structure Input where
  graph : Graph
  vertices : List Nat
  k : Nat
  nodup : vertices.Nodup
  valid : k ≤ vertices.length

namespace Input

variable (X : Input)

def n := X.vertices.length
def r := X.n - X.k
def yes := X.graph.Colorable X.vertices X.r
def remaining := X.graph.peel X.vertices X.r
def N := X.remaining.length
def t := X.N - X.r
def reduced := X.graph.relabel X.remaining
@[irreducible] def fieldData := sampleField X.n

theorem field_order : 128 * (X.n+1) ≤ X.fieldData.values.length ∧
    X.fieldData.values.length ≤ (128 * (X.n+1))^2 := by
  unfold fieldData
  exact sample_bounds _

theorem order : X.N ≤ X.n :=
  (X.graph.peel_specification X.nodup X.valid).2.2.1

theorem rank : X.t ≤ X.N := Nat.sub_le _ _
theorem parameter : X.t ≤ X.k :=
  (X.graph.peel_specification X.nodup X.valid).2.2.2.1

theorem degree (v : Nat) (h : v < X.N) :
    X.reduced.complement.degree (List.range X.N) v < X.t :=
  (X.graph.peel_specification X.nodup X.valid).2.2.2.2.1 v h

theorem reduction : X.yes ↔
    ∃ w ∈ Circuit.parts X.reduced.choices X.N (fun _ => true), Graph.gain w = X.t :=
  (X.graph.peel_specification X.nodup X.valid).2.2.2.2.2

theorem enough : 128 * (X.N+1) ≤ X.fieldData.values.length :=
  Nat.le_trans (Nat.mul_le_mul_left 128 (Nat.add_le_add_right X.order 1))
    X.field_order.1

theorem labels : X.N ≤ X.fieldData.values.length := by
  have := X.enough
  omega

/-- All algebraic data are computed from the input. -/
def setup := @residual X.fieldData.carrier X.fieldData.field X.fieldData.param.ct
  X.reduced X.N X.t X.rank X.degree
  X.fieldData.values X.fieldData.distinct X.labels

/-- Number of independent field draws. -/
def draws := (names X.N).length

/-- Evaluate one trial. This function does not enumerate the sample space. -/
def run (xs : List X.fieldData.carrier) : Bool := X.setup.cachedAccept xs

/-- Counting specification. Do not evaluate this for nontrivial inputs. -/
def samples := assignments X.fieldData.values X.draws

theorem sample_count :
    X.samples.length = X.fieldData.values.length ^ X.draws :=
  assignments_length _ _

theorem no_false_positive (no : ¬ X.yes) (xs : List X.fieldData.carrier) :
    X.run xs = false := by
  rw [run, X.setup.cachedAccept_eq]
  exact X.setup.reject (fun h => no (X.reduction.mpr h)) xs

theorem false_negative_bound (yes : X.yes) :
    128 * (X.samples.length - X.samples.countP X.run) < X.samples.length := by
  rw [sample_count, show X.run = X.setup.accept from X.setup.cachedAccept_eq]
  exact X.setup.hit_bound X.fieldData.param.ct
    (point_injective X.fieldData.distinct X.labels)
    X.fieldData.values X.fieldData.distinct X.enough X.rank (X.reduction.mp yes)

theorem search_bound :
    ∀ f, Cost.search X.setup.pres X.t (X.setup.jobs f) ≤ 49 * X.n * X.k^4 * 2^X.k :=
  X.setup.budget X.order X.parameter X.degree

theorem storage_bound (ht : 0 < X.t) :
    Cost.storage X.n X.N X.t ≤ X.n^2 + 26 * X.n * 2^X.k :=
  Cost.storage_bound ht X.rank X.order X.parameter

end Input

/-- All graph and algebra data except the random draws are constructed.
    The final two conjuncts concern the specific search and storage budgets. -/
theorem decision (X : Input) :
    (¬ X.graph.Colorable X.vertices (X.vertices.length - X.k) →
      ∀ xs, X.run xs = false) ∧
    (X.graph.Colorable X.vertices (X.vertices.length - X.k) →
      128 * (X.samples.length - X.samples.countP X.run) < X.samples.length) ∧
    (∀ f, Cost.search X.setup.pres X.t (X.setup.jobs f) ≤ 49 * X.n * X.k^4 * 2^X.k) ∧
    (0 < X.t → Cost.storage X.n X.N X.t ≤ X.n^2 + 26 * X.n * 2^X.k) :=
  ⟨X.no_false_positive, X.false_negative_bound, X.search_bound, X.storage_bound⟩

end DualColoring
