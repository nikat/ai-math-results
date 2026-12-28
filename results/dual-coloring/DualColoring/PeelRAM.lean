import DualColoring.FilterRAM
import DualColoring.Dispatch
import DualColoring.ParallelPeel

/-!
# Compiling degree deletion and relabeling from the input graph

For a fixed ordered vertex set of size n and a fixed color limit, the
unrolled program takes only the original adjacency indicators as inputs.
It produces a padded residual matrix and all possible residual-size
indicators. There are n synchronous rounds and two passes to compact
the columns and rows. The program works even when the residual size
depends on the graph.
-/

namespace DualColoring.RAM
open Lean.Grind

variable {Ω F : Type} [CommSemiring F] {A : Mem Ω F}
variable (ct : ∀ z : F, z+z=0) (G : Ω → Graph) (V : List Nat) (r : Nat)

private def unitCost (n : Nat) := n + (n * ((n+1)*3) + 1)

include ct in
private theorem vertex (k u : Nat) (hu : u ∈ V)
    (raw : ∀ a ∈ V, ∀ b ∈ V, A.Has (fun w => bit ((G w).adj a b)))
    (prev : ∀ a ∈ V, A.Has (fun w => bit ((G w).live V r k a))) :
    Build A (unitCost V.length)
      (fun B => B.Has (fun w => bit ((G w).live V r (k+1) u))) := by
  let keep := fun w a => (G w).adj u a && (G w).live V r k a
  have neighbors := Build.batch V 1
    (fun a (B : Mem Ω F) => B.Has (fun w => bit (keep w a)))
    (fun _ {_ _} e h => h.mono e)
    (fun a ha => Build.bitAnd (raw u hu a ha) (prev a ha))
  rw [Nat.mul_one] at neighbors
  unfold unitCost
  refine neighbors.bind fun _ e bits => ?_
  refine (filterThreshold ct V r (keep := keep) bits).bind fun _ e' high => ?_
  simp only [Graph.live, Graph.degree, List.filter_filter]
  exact Build.bitAnd (((prev u hu).mono e).mono e') high

include ct in
private theorem peelLive (k : Nat)
    (raw : ∀ a ∈ V, ∀ b ∈ V, A.Has (fun w => bit ((G w).adj a b))) :
    Build A (k * (V.length * unitCost V.length))
      (fun B => ∀ a ∈ V, B.Has (fun w => bit ((G w).live V r k a))) := by
  induction k with
  | zero =>
    rw [Nat.zero_mul]
    exact Build.pure (fun _ _ => Has.lit A (bit true))
  | succ k ih =>
    rw [Nat.succ_mul]
    refine ih.bind fun B e prev => ?_
    exact Build.batch V (unitCost V.length)
      (fun a (C : Mem Ω F) => C.Has (fun w => bit ((G w).live V r (k+1) a)))
      (fun _ {_ _} ext h => h.mono ext)
      (fun a ha => vertex ct G V r k a ha
        (fun i hi j hj => (raw i hi j hj).mono e) prev)

/-- Compact the residual adjacency matrix, padding unused positions by zero. -/
def paddedAdj (H : Graph) (W : List Nat) (i j : Nat) : Bool :=
  if i < W.length ∧ j < W.length then (H.relabel W).adj i j else false

private theorem shift_zero (f : Nat → F) {W : List Nat} {i : Nat}
    (hi : W.length ≤ i) : shift (fun _ => 0) f W i = 0 := by
  induction W generalizing i with
  | nil => rfl
  | cons a l ih =>
    cases i with
    | zero => simp at hi
    | succ i => exact ih (Nat.le_of_succ_le_succ hi)

private theorem shifted_adj (H : Graph) (W : List Nat) (i j : Nat) :
    shift (fun _ => 0) (fun a => shift (fun _ => 0)
      (fun b => (bit (H.adj a b) : F)) W j) W i = bit (paddedAdj H W i j) := by
  unfold paddedAdj
  by_cases hi : i < W.length
  · rw [shift_get _ hi]
    by_cases hj : j < W.length
    · rw [shift_get _ hj, if_pos ⟨hi,hj⟩]; rfl
    · rw [shift_zero _ (Nat.le_of_not_gt hj), if_neg (fun h => hj h.2)]; rfl
  · rw [shift_zero _ (Nat.le_of_not_gt hi), if_neg (fun h => hi h.1)]; rfl

private def passCost (n : Nat) := n * (n * (n * 3))

include ct in
private theorem compact (keep : Ω → Nat → Bool)
    (raw : ∀ a ∈ V, ∀ b ∈ V, A.Has (fun w => bit ((G w).adj a b)))
    (flags : ∀ a ∈ V, A.Has (fun w => bit (keep w a))) :
    Build A (passCost V.length + passCost V.length)
      (fun B => ∀ i < V.length, ∀ j < V.length,
        B.Has (fun w => bit (paddedAdj (G w) (V.filter (keep w)) i j))) := by
  let col := fun w j a => shift (fun _ => 0)
    (fun b => (bit ((G w).adj a b) : F)) (V.filter (keep w)) j
  have rows := Build.batch V (V.length * (V.length*3))
    (fun a (B : Mem Ω F) => ∀ j < V.length, B.Has (fun w => col w j a))
    (fun _ {_ _} e h j hj => (h j hj).mono e)
    (fun a ha => filterShift ct (f := fun w b => bit ((G w).adj a b))
      V V.length (fun _ => 0) flags (raw a ha))
  refine rows.bind fun B e h => ?_
  have cols := Build.batch (List.range V.length) (V.length * (V.length*3))
    (fun j (C : Mem Ω F) => ∀ i < V.length,
      C.Has (fun w => shift (fun _ => 0) (col w j) (V.filter (keep w)) i))
    (fun _ {_ _} ext g i hi => (g i hi).mono ext)
    (fun j hj => filterShift ct (f := fun w => col w j) V V.length (fun _ => 0)
      (fun a ha => (flags a ha).mono e) (fun a ha => h a ha j (List.mem_range.mp hj)))
  rw [List.length_range] at cols
  refine cols.map fun _ _ ready i hi j hj => ?_
  simpa only [col, shifted_adj] using ready j (List.mem_range.mpr hj) i hi

private theorem peel_budget (n : Nat) :
    n * (n * unitCost n) + (n * ((n+1)*3) + (passCost n + passCost n))
      ≤ 4 * (n+1)^4 := by
  unfold unitCost passCost
  grind

include ct

/-- A single fixed graph-independent program computes all possible dispatch
bits and the residual matrix. There is no assumption on the final order. -/
theorem peelDispatch (nd : V.Nodup)
    (raw : ∀ a ∈ V, ∀ b ∈ V, A.Has (fun w => bit ((G w).adj a b))) :
    Build A (4 * (V.length+1)^4)
      (fun B => (∀ N ≤ V.length, B.Has (fun w => bit (decide (((G w).peel V r).length = N)))) ∧
        (∀ i < V.length, ∀ j < V.length,
          B.Has (fun w => bit (paddedAdj (G w) ((G w).peel V r) i j)))) := by
  simp only [Graph.peel_parallel _ V r nd]
  refine Build.weaken ?_ (peel_budget V.length)
  refine (peelLive ct G V r V.length raw).bind fun _ e live => ?_
  refine (filterLengths ct V live).bind fun _ e' sizes => ?_
  refine (compact ct G V (fun w => (G w).live V r V.length)
    (fun a ha b hb => ((raw a ha b hb).mono e).mono e')
    (fun a ha => (live a ha).mono e')).map fun _ ext adj => ?_
  exact ⟨fun i hi => (sizes i hi).mono ext, adj⟩

theorem peelLength (N : Nat) (nd : V.Nodup)
    (raw : ∀ a ∈ V, ∀ b ∈ V, A.Has (fun w => bit ((G w).adj a b))) :
    Build A (4 * (V.length+1)^4)
      (fun B => B.Has (fun w => bit (decide (((G w).peel V r).length = N)))) := by
  refine (peelDispatch ct G V r nd raw).map fun B _ h => ?_
  by_cases le : N ≤ V.length
  · exact h.1 N le
  · have ne (w : Ω) : ((G w).peel V r).length ≠ N := by
      have sub := ((G w).peel_correct nd r).1.length_le
      omega
    simp only [ne, decide_false]
    exact Has.lit B _

/-- Restrict to a fixed residual order and omit the unused rows and columns. -/
theorem peelAdj (N : Nat) (nd : V.Nodup)
    (raw : ∀ a ∈ V, ∀ b ∈ V, A.Has (fun w => bit ((G w).adj a b)))
    (size : ∀ w, ((G w).peel V r).length = N) :
    Build A (4 * (V.length+1)^4) (fun B => ∀ i < N, ∀ j < N,
      B.Has (fun w => bit (((G w).relabel ((G w).peel V r)).adj i j))) := by
  refine (peelDispatch ct G V r nd raw).map fun B _ h i hi j hj => ?_
  by_cases le : N ≤ V.length
  · simpa only [paddedAdj, size, hi, hj, and_self, ↓reduceIte] using
      h.2 i (Nat.lt_of_lt_of_le hi le) j (Nat.lt_of_lt_of_le hj le)
  · exact .inr ⟨0, funext fun w => False.elim (le
      ((size w) ▸ ((G w).peel_correct nd r).1.length_le))⟩

/-- Share the peeling pass across all branches. Each branch can access the
original inputs and the compacted matrix on its own restricted domain. -/
theorem peelExecute {c : Nat} (nd : V.Nodup)
    (raw : ∀ a ∈ V, ∀ b ∈ V, A.Has (fun w => bit ((G w).adj a b)))
    (x : Ω → F)
    (job : ∀ N ≤ V.length, ∀ B : Mem {w // ((G w).peel V r).length = N} F,
      A.restrict (fun w => ((G w).peel V r).length = N) ≤ B →
      (∀ i < N, ∀ j < N, B.Has (fun w =>
        bit (((G w.val).relabel ((G w.val).peel V r)).adj i j))) →
      Build B c (fun C => C.Has (fun w => x w.val))) :
    Build A (4*(V.length+1)^4 + (V.length+1)*(c+2)) (fun B => B.Has x) := by
  refine (peelDispatch ct G V r nd raw).bind fun B e h => ?_
  let size := fun w => ((G w).peel V r).length
  have bound (w : Ω) : size w ≤ V.length := ((G w).peel_correct nd r).1.length_le
  refine dispatch (d := 0) (c := c) size bound x
    (fun i hi => Build.pure (h.1 i hi)) (fun N hn => job N hn _ ?_ ?_)
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := hy.unrestrict
    exact (hz.mono e).restrict _
  · intro i hi j hj
    have input := (h.2 i (Nat.lt_of_lt_of_le hi hn) j
      (Nat.lt_of_lt_of_le hj hn)).restrict (fun w => size w = N)
    have len (w : {w // size w = N}) : ((G w.val).peel V r).length = N := w.property
    simpa only [paddedAdj, len, hi, hj, and_self, ↓reduceIte] using input

end DualColoring.RAM
