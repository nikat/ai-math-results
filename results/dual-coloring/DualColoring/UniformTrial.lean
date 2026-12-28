import DualColoring.UniformDecision

/-!
# Uniform execution with the final tables evaluated on demand

The same search can run with just the preceding arithmetic tables. A
deferred call computes a pair of entries with ten preceding-table reads,
one set of digit splits and two packings. The compact meter allows sixteen
times the original charge for the residual computation. Every scalar
operation there already has an allowance of at least ten word steps.
-/
namespace DualColoring.Uniform
open RAM

def smallRun (n k : Nat) (hk : k ≤ n) (G : Graph) (xs : Vec) : Work Bool :=
  let K := compact n
  let W := reduce G n k
  let r := residualRun K.1 (G.relabel W.val) (Nat.sub_le W.val.length (n-k))
    (surviving G n k hk).2.2 xs
  ⟨decide (r.val ≠ K.1.zero), K.2 + (W.cost + (256*(n+1)^2 + 16*r.cost))⟩

def solveCompact (n k : Nat) (a : Array Bool) (xs : Vec) : Work Bool :=
  if hk : k ≤ n then smallRun n k hk (graph n a) xs else tick 4 false

theorem compact_answer (n k : Nat) (a : Array Bool) (xs : Vec) :
    (solveCompact n k a xs).val = (solve n k a xs).val := by
  unfold solveCompact solve
  split
  · simp only [smallRun,runGraph,(SetupMachine.run_eq n).1,compact_direct]
    rfl
  · rfl

theorem compact_charge (n k : Nat) (a : Array Bool) (xs : Vec) :
    (solveCompact n k a xs).cost ≤ 16 * (solve n k a xs).cost := by
  unfold solveCompact solve
  split
  · simp only [smallRun,runGraph,(SetupMachine.run_eq n).1,compact_direct, direct]
    have h := Nat.le_trans (compact_cost n) (SetupMachine.lower n)
    omega
  · exact (by decide : 4 ≤ 16 * 4)

theorem compact_ram (n k : Nat) (hk : k ≤ n) :
    (∀ a xs, (solveCompact n k a xs).cost ≤ 16 * budget n k ∧
      (solveCompact n k a xs).cost ≤ 2^40 * (n+1)^7 * 2^k) ∧
    Correct (List.range (compact n).1.tab.q) (List.range n) k
      (fun G xs => (solveCompact n k (matrix n G) xs.toArray).val) := by
  constructor
  · intro a xs
    have h := compact_charge n k a xs
    have b := solve_bound hk a xs
    refine ⟨Nat.le_trans h (Nat.mul_le_mul_left _ b.1),
      Nat.le_trans h (Nat.le_trans (Nat.mul_le_mul_left _ b.2.1) ?_)⟩
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.le_refl _
  · simp only [compact_direct,compact_answer]
    exact correct hk

end DualColoring.Uniform
