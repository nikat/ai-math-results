import DualColoring.UniformAddress
import DualColoring.UniformLazy

/-!
# Uniform search with recursive scalar arithmetic

Only the two four-cell base tables remain. Charge the full recursive price
on every unit of residual work as well as a separate setup payment.
-/
namespace DualColoring.Uniform
open RAM

def recursiveRun (n k : Nat) (hk : k ≤ n) (G : Graph) (xs : Vec) : Work Bool :=
  let K := lazyField n
  let W := reduce G n k
  let r := residualRun K.1 (G.relabel W.val) (Nat.sub_le W.val.length (n-k))
    (surviving G n k hk).2.2 xs
  ⟨decide (r.val ≠ K.1.zero), K.2 + (W.cost + (256*(n+1)^2 + (K.2+1)*r.cost))⟩

def solveRecursive (n k : Nat) (a : Array Bool) (xs : Vec) : Work Bool :=
  if hk : k ≤ n then recursiveRun n k hk (graph n a) xs else tick 4 false

theorem recursive_answer (n k : Nat) (a : Array Bool) (xs : Vec) :
    (solveRecursive n k a xs).val = (solve n k a xs).val := by
  unfold solveRecursive solve
  split
  · simp only [recursiveRun,runGraph,(SetupMachine.run_eq n).1,lazy_direct]
    rfl
  · rfl

private theorem inflate (p d w i c : Nat) (hi : 1 ≤ i) :
    p + (w + (i + (p+1)*c)) ≤ (p+1)*(d + (w + (i+c))) := by
  have h : p ≤ p*i := Nat.le_mul_of_pos_right _ hi
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul]
  omega

theorem recursive_charge (n k : Nat) (a : Array Bool) (xs : Vec) :
    (solveRecursive n k a xs).cost ≤ ((lazyField n).2 + 1) * (solve n k a xs).cost := by
  unfold solveRecursive solve
  split
  · simp only [recursiveRun,runGraph,(SetupMachine.run_eq n).1,lazy_direct,direct]
    exact inflate _ _ _ _ _ (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _)))
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

/-- Only a polynomial factor is needed to absorb even the coarse bound
on recursive arithmetic. The sharper price is cubic in the field bit count. -/
theorem recursive_ram (n k : Nat) (hk : k ≤ n) :
    (∀ a xs, (solveRecursive n k a xs).cost ≤ 2^53*(n+1)^8*2^k) ∧
    Correct (List.range (lazyField n).1.tab.q) (List.range n) k
      (fun G xs => (solveRecursive n k (matrix n G) xs.toArray).val) := by
  constructor
  · intro a xs
    have h := lazy_bound n
    rw [Nat.pow_one] at h
    have le : (lazyField n).2 + 1 ≤ 2^17*(n+1) := by omega
    refine Nat.le_trans (recursive_charge n k a xs) (Nat.le_trans
      (Nat.mul_le_mul le (solve_bound hk a xs).2.1) (Nat.le_of_eq ?_))
    rw [← Nat.mul_assoc, Nat.mul_mul_mul_comm, ← Nat.pow_succ']
  · simp only [lazy_direct,recursive_answer]
    exact correct hk

end DualColoring.Uniform
