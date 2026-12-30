import DualColoring.DirectFastPlan

/-!
# Unpadded clique masks

The implementation needs only the earlier-neighbor list. A mask using
any other position has zero weight. For all other masks a direct test on
the listed vertices suffices. The old padded slot semantics are used
solely in the proof of the cell equation.
-/

namespace DualColoring.Direct.Fast
open Lean.Grind
open Binary Circuit Square Convolution Sieve
open Uniform (Work walk tick)

def cellRate (r u m : Nat) := 128*((r+u+1)^2 + (m+1)*(r+1))

variable (S : Supply) (K : Kernel) (y : Edge → S.carrier)

def cell (v : Nat) (us : List Nat) (m : Nat) (s : Mask) : Work S.carrier :=
  let p := positions K.t s
  let leaf := fun i : Nat => us[i]?.getD 0
  let b := v :: p.map leaf
  let ok := p.all (fun i => decide (i < us.length)) &&
    b.all (fun x => b.all (fun z => !K.G.adj x z))
  tick (cellRate p.length us.length m) (if ok then prod (fun i => y (v,leaf i)) p else 0)

theorem cell_val {v : Nat} (hv : v<K.N) (m : Nat) (s : Mask) :
    (cell S K y v (Neigh K v) m s).val =
      cliqueCell (makeSlots K.G hv K.rank (K.degree v hv)) y s := by
  let J := makeSlots K.G hv K.rank (K.degree v hv)
  let U := Neigh K v
  let p := positions K.t s
  have eq : J.active = List.range U.length := rfl
  have live : p.all (fun i => J.active.contains i) =
      p.all (fun i => decide (i<U.length)) := by simp [eq]
  unfold cell cliqueCell validCell
  simp only [Uniform.tick_val]
  rw [live]
  cases a : p.all (fun i => decide (i<U.length)) with
  | false => simp
  | true =>
    let leaf := fun i : Nat => U[i]?.getD 0
    have hit : ∀ i ∈ p, leaf i = slotLeaf J i := by
      intro i hi
      have lt : i < U.length := of_decide_eq_true (List.all_eq_true.mp a i hi)
      have small := Nat.lt_trans lt (neigh_lt K hv)
      let rest := (List.range v).filter (fun i => !K.G.complement.adj v i) ++
        (List.range (K.N-v)).map (fun i => v + i)
      change U[i]?.getD 0 = ((U++rest).take K.t)[i]?.getD 0
      rw [List.getElem?_take,ite_eq_left small,List.getElem?_append_left lt]
    have e : p.map leaf = p.map (slotLeaf J) := List.map_congr_left hit
    have f : prod (fun i => y (v,leaf i)) p = prod (fun i => y (v,slotLeaf J i)) p :=
      prod_congr (fun i hi => by rw [hit i hi])
    rw [e,f]

theorem cell_cost {v : Nat} (hv : v<K.N) (m : Nat) (s : Mask) (hs : s ∈ masks (layout K.t)) :
    (cell S K y v (Neigh K v) m s).cost ≤ cellRate K.t K.t m := by
  have a : (positions K.t s).length ≤ K.t := by
    rw [positions,List.length_map]; exact Uniform.mask_le hs
  have b := neigh_lt K hv
  simp only [cell,Uniform.tick_cost]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.pow_le_pow_left (by omega) _) (Nat.mul_le_mul_left _ (by omega)))

def table (v : Nat) : Work (A S K.t) := do
  let us ← tick (64*(K.N+1)) (Neigh K v)
  let m ← tick (64*(K.N+1)^2) (M K)
  let z ← walk (masks (layout K.t)) (cell S K y v us m)
  tick (traversal K.t) (decode S.param.ct K.t z)

theorem table_val {v : Nat} (hv : v<K.N) :
    (table S K y v).val = Direct.table S.param.ct K y v hv := by
  simp only [table,Uniform.bind_val,Uniform.tick_val,Uniform.walk_val,
    cell_val S K y hv,Direct.table]

theorem table_cost {v : Nat} (hv : v<K.N) : (table S K y v).cost ≤ fee S K := by
  have h := Uniform.walk_bound (masks (layout K.t)) (cell S K y v (Neigh K v) (M K))
    (cell_cost S K y hv (M K))
  rw [Uniform.size_masks,Nat.mul_comm] at h
  have pos : 0<2^K.t := Nat.pow_pos (by decide)
  simp only [table,Uniform.bind_cost,Uniform.tick_val,Uniform.tick_cost]
  refine Nat.le_trans (Nat.add_le_add (Nat.le_mul_of_pos_right _ pos)
    (Nat.add_le_add (Nat.le_mul_of_pos_right _ pos) (Nat.add_le_add h (Nat.le_refl _)))) ?_
  rw [traversal,← Nat.add_mul,← Nat.add_mul,← Nat.add_mul,fee]
  apply Nat.mul_le_mul_right
  unfold cellRate passRate productRate
  grind

end DualColoring.Direct.Fast
