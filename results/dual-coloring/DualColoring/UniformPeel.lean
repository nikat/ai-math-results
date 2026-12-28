import DualColoring.UniformBase
import DualColoring.ParallelPeel

/-!
# Uniform low-degree reduction

A round computes all degrees against the same current list. Visited vertices
are charged individually, including one constant-time matrix access per
candidate neighbor. The surviving list is reused as the next round's input.
-/

namespace DualColoring.Uniform

/-- Sixteen steps cover a matrix query. Eight more cover the list test,
advancing the cursor, the conditional increment and loop control. -/
def scanDegree (G : Graph) (v : Nat) : List Nat → Work Nat
  | [] => tick 4 0
  | u :: us => do
    let edge ← tick 16 (G.adj v u)
    let d ← scanDegree G v us
    tick 8 (if edge then d+1 else d)

theorem scanDegree_eq (G : Graph) (v : Nat) (V : List Nat) :
    (scanDegree G v V).val = G.degree V v := by
  induction V with
  | nil => rfl
  | cons u us ih =>
    simp only [scanDegree, bind_val, tick_val, ih, Graph.degree, List.filter_cons]
    split <;> rfl

theorem scanDegree_cost (G : Graph) (v : Nat) (V : List Nat) :
    (scanDegree G v V).cost = 4 + 24*V.length := by
  induction V with
  | nil => rfl
  | cons u us ih =>
    simp only [scanDegree, bind_cost, tick_cost, ih, List.length_cons, Nat.mul_succ]
    omega

def keepLarge (G : Graph) (r : Nat) (V : List Nat) : List Nat → Work (List Nat)
  | [] => tick 4 []
  | u :: us => do
    let d ← scanDegree G u V
    let kept ← keepLarge G r V us
    tick 12 (if r ≤ d then u :: kept else kept)

theorem keepLarge_eq (G : Graph) (r : Nat) (V us : List Nat) :
    (keepLarge G r V us).val = us.filter (fun u => decide (r ≤ G.degree V u)) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [keepLarge,bind_val,tick_val,scanDegree_eq,ih,List.filter_cons,decide_eq_true_eq]

theorem keepLarge_cost (G : Graph) (r : Nat) (V us : List Nat) :
    (keepLarge G r V us).cost = 4 + us.length*(16+24*V.length) := by
  induction us with
  | nil => simp [keepLarge]
  | cons u us ih =>
    simp only [keepLarge, bind_cost, tick_cost, scanDegree_cost, ih,
      List.length_cons, Nat.succ_mul]
    omega

def rounds (G : Graph) (V : List Nat) (r : Nat) : Nat → Work (List Nat)
  | 0 => tick 4 V
  | j+1 => do
    let live ← rounds G V r j
    let next ← keepLarge G r live live
    tick 12 next

theorem rounds_eq (G : Graph) (V : List Nat) (r j : Nat) :
    (rounds G V r j).val = G.roundList V r j := by
  induction j with
  | zero => exact (G.round_zero V r).symm
  | succ j ih =>
    simp only [rounds,bind_val,tick_val,keepLarge_eq,ih,G.round_succ]

theorem rounds_cost (G : Graph) (V : List Nat) (r j : Nat) :
    (rounds G V r j).cost ≤ 4 + j * (16 + V.length*(16+24*V.length)) := by
  induction j with
  | zero => simp [rounds]
  | succ j ih =>
    have le : (rounds G V r j).val.length ≤ V.length := by
      rw [rounds_eq, Graph.roundList]
      exact List.length_filter_le _ _
    have small := Nat.mul_le_mul le (Nat.add_le_add_left (Nat.mul_le_mul_left 24 le) 16)
    simp only [rounds,bind_cost,tick_cost,keepLarge_cost]
    rw [Nat.succ_mul j]
    omega

/-- The initialization charge includes construction of the vertex list. -/
def reduce (G : Graph) (n k : Nat) : Work (List Nat) := do
  let V ← tick (8*n+8) (List.range n)
  rounds G V (n-k) n

theorem reduce_eq (G : Graph) (n k : Nat) :
    (reduce G n k).val = G.peel (List.range n) (n-k) := by
  simp only [reduce,bind_val,tick_val,rounds_eq,Graph.roundList,
    G.peel_parallel _ _ List.nodup_range,List.length_range]

theorem reduce_cost (G : Graph) (n k : Nat) :
    (reduce G n k).cost ≤ 1000*(n+1)^3 := by
  have h := rounds_cost G (List.range n) (n-k) n
  rw [List.length_range] at h
  simp only [reduce,bind_cost,tick_cost,tick_val]
  refine Nat.le_trans (Nat.add_le_add_left h _) ?_
  grind

end DualColoring.Uniform
