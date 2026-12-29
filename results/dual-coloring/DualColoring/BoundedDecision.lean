import DualColoring.BoundedScan
import DualColoring.BoundedField

/-!
# A fixed program for the numeric decision algorithm

The initial register contains the dimensions, the adjacency matrix
and the random tape. The field tables and survivor list are computed
from that register. The same code works for all dimensions.
-/

namespace DualColoring.Uniform.Bounded
open Machine (Val Op Enc put)

/-- A context exposing the four raw inputs suffices to run the solver. -/
theorem Real.solver {Γ : Ctx} {a : Γ.X → Array Bool} {xs : Γ.X → Vec}
    (hn : P Γ Γ.n) (hk : P Γ Γ.k) (ha : P Γ a) (hx : P Γ xs) :
    D Γ (fun x => (solve (Γ.n x) (Γ.k x) (a x) (xs x)).val) := by
  let G := fun x => graph (Γ.n x) (a x)
  let W := fun x => (reduce (G x) (Γ.n x) (Γ.k x)).val
  let N := fun x => (W x).length
  let t := fun x => N x - (Γ.n x - Γ.k x)
  have field := Real.generate hn
  have adj : Adj Γ G := graph_adj hn ha
  have live : P Γ W := reduce_p hn hk adj
  have size : P Γ N := live.length
  have rank : P Γ t := size.sub (hn.sub hk)
  have law := fun x => surviving (G x) (Γ.n x) (Γ.k x) (Γ.hk x)
  have result := Real.residual field (Small.generatedOrder Γ) (adj.relabel live)
    size rank (fun x => (law x).1) (fun x => (law x).2.1)
    (fun x => Nat.sub_le _ _) (fun x => (law x).2.2) hx
  refine (result.beq field.zero.big).not.eq ?_
  intro x
  simp only [solve, dif_pos (Γ.hk x), runGraph, (SetupMachine.run_eq (Γ.n x)).1]
  have ne (i j : Nat) : (!(i == j)) = decide (i ≠ j) := by
    apply Bool.eq_iff_iff.mpr
    simp
  exact ne _ _

private structure Instance where
  n : Nat
  k : Nat
  hk : k ≤ n
  matrix : Array Bool
  tape : Vec

private def inputs : Ctx where
  X := Instance
  n := Instance.n
  k := Instance.k
  hk := Instance.hk
  reg x := put ((x.n,x.k),(x.matrix,x.tape))

/-- The program is chosen before both dimensions and all input words.
The equality is pointwise, including matrices and tapes outside the
distribution used by the one-sided error theorem. -/
theorem fixed : ∃ c : Code true, ∀ (n k : Nat), k ≤ n →
    ∀ (a : Array Bool) (xs : Vec),
      c.run n k (put ((n,k),(a,xs))) = put (solve n k a xs).val := by
  have input : P inputs (fun x => ((x.n,x.k),(x.matrix,x.tape))) :=
    ⟨.arg,fun _ => rfl⟩
  obtain ⟨c,eq⟩ := Real.solver input.fst.fst input.fst.snd input.snd.fst input.snd.snd
  exact ⟨c,fun n k hk a xs => eq ⟨n,k,hk,a,xs⟩⟩

end DualColoring.Uniform.Bounded
