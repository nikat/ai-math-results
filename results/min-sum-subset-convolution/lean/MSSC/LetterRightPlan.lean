import MSSC.LetterRightSlice
import MSSC.LetterEngine

/-! A one-copy integral decomposition. For a given output, all first
inputs with the same right letter share one linear form. In particular
the number of local mask addresses does not multiply the term count. -/
namespace MSSC.RAM.Flow.LetterK.Spec
open Covering Kron

variable {s r : Nat} (L : Spec s r)

local notation "A₀" => L.R*2^L.t*L.xs.length
local notation "B₀" => L.ys.length
local notation "C₀" => L.R*L.zs.length

def rightTerm (c : Fin (C₀)) (Y : Index s) :
    Tensor.Term (Fin (A₀)) (Fin (B₀)) (Fin (C₀)) 1 where
  left x := L.T.tensor (x 0) (lookup L.ys L.ys_pos Y) c
  right y := if L.ys[y 0] = Y then 1 else 0
  output z := if c = z 0 then 1 else 0

def rightPlan : Plan (A₀) (B₀) (C₀) 1 :=
  (List.finRange (C₀)).flatMap fun c => (L.rightSlice c).map (L.rightTerm c)

def rightCount : Nat :=
  L.R*(r*(Quota.ways L.h L.q * 2^(L.h-L.q))) * Quota.ways (s-L.h) (L.y-L.q)

theorem rightPlan_length : L.rightPlan.length = L.rightCount := by
  simp only [rightPlan,List.length_flatMap,List.length_map,L.rightSlice_length,
    List.map_const',List.sum_replicate_nat,List.length_finRange,L.dimensions.2.2,rightCount]

private theorem single_sum {α : Type} [DecidableEq α] (us : List α) (u : α) (v : Int)
    (nd : us.Nodup) (support : v ≠ 0 → u ∈ us) :
    (us.map fun t => if u = t then v else 0).sum = v := by
  induction us with
  | nil =>
    have e : v = 0 := Decidable.byContradiction fun ne => by cases support ne
    simp [e]
  | cons t us ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons]
    by_cases eq : u = t
    · subst t
      have off : (us.map fun t => if u = t then v else 0) = List.replicate us.length 0 := by
        apply List.map_eq_replicate_iff.mpr
        intro t ht
        exact ite_eq_right fun e : u = t => absent (e.symm ▸ ht)
      rw [ite_eq_left rfl,off,List.sum_replicate_int,Int.mul_zero,Int.add_zero]
    · rw [ite_eq_right eq,Int.zero_add]
      exact ih tail fun ne => (List.mem_cons.mp (support ne)).resolve_left eq

private theorem right_lookup (y : Fin (B₀)) : lookup L.ys L.ys_pos L.ys[y] = y := by
  have nd : L.ys.Nodup := slice_nodup _ _
  apply Fin.ext
  exact nd.getElem_inj.mp (lookup_get _ L.ys_pos _ (List.get_mem _ y))

private theorem right_sum (x : Word (A₀) 1) (y : Word (B₀) 1)
    (z : Word (C₀) 1) (c : Fin (C₀)) :
    ((L.rightSlice c).map fun Y => (L.rightTerm c Y).entry x y z).sum =
      L.T.tensor (x 0) (y 0) c * (if c = z 0 then 1 else 0) := by
  let v := L.T.tensor (x 0) (y 0) c * (if c = z 0 then 1 else 0)
  have support (ne : v ≠ 0) : L.ys[y 0] ∈ L.rightSlice c := by
    apply L.rightSlice_support c (x 0)
    intro h
    exact ne (by simp [v,h])
  refine Eq.trans ?_ (single_sum _ _ v (L.rightSlice_nodup c) support)
  apply congrArg List.sum
  apply List.map_congr_left
  intro Y _
  by_cases e : L.ys[y 0] = Y
  · subst Y
    simp only [rightTerm,Tensor.Term.entry,L.right_lookup,ite_true,Int.mul_one,v]
  · simp only [rightTerm,Tensor.Term.entry,ite_eq_right e,Int.mul_zero,Int.zero_mul]

private theorem flat_sum {α : Type} (xs : List α) (f : α → List Int) :
    (xs.flatMap f).sum = (xs.map (fun x => (f x).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.sum_append,ih,List.map_cons,List.sum_cons]

theorem rightPlan_correct : Tensor.Represents L.T.tensor L.rightPlan := by
  intro x y z
  rw [rightPlan,List.map_flatMap,flat_sum]
  simp only [List.map_map,Function.comp_def,L.right_sum,List.finRange,List.map_ofFn]
  change sigma (C₀) (fun c => L.T.tensor (x 0) (y 0) c * (if c = z 0 then 1 else 0)) = _
  rw [sigma_single (z 0)]
  · change _ = 1 * L.T.tensor (x 0) (y 0) (z 0)
    rw [ite_eq_left rfl,Int.mul_one,Int.one_mul]
  · intro c ne
    rw [ite_eq_right ne,Int.mul_zero]

theorem rightPlan_fits : Kron.Fits L.T.tensor L.rightCount := by
  refine ⟨1,Nat.zero_lt_one,L.rightPlan,L.rightPlan_correct,?_⟩
  exact Nat.le_of_eq (L.rightPlan_length.trans (Nat.pow_one _).symm)

theorem rightPlan_binary {u : Tensor.Term (Fin (A₀)) (Fin (B₀)) (Fin (C₀)) 1}
    (mem : u ∈ L.rightPlan) :
    (∀ x, u.left x = 0 ∨ u.left x = 1) ∧ (∀ y, u.right y = 0 ∨ u.right y = 1) ∧
    (∀ z, u.output z = 0 ∨ u.output z = 1) := by
  obtain ⟨c,_,term⟩ := List.mem_flatMap.mp mem
  obtain ⟨Y,_,rfl⟩ := List.mem_map.mp term
  simp only [rightTerm,DonorK.LocalTensor.tensor]
  refine ⟨?_,?_,?_⟩ <;> intro i <;> split <;> simp

theorem rightPlan_powers (m : Nat) :
    let A := Profile.shortPlan L.rightPlan m
    Tensor.Represents L.T.tensor A ∧ A.length = L.rightCount^m ∧
    ExactForAll L.T.tensor A := by
  have rep := Profile.shortPlan_correct _ L.rightPlan_correct m
  refine ⟨rep,?_,fun e₁ e₂ e₃ => blockFactor_exact rep e₁ e₂ e₃⟩
  have move {a b : Nat} (e : a = b) (A : Plan (A₀) (B₀) (C₀) a) :
      (Tensor.transport e A).length = A.length := by
    cases e
    rfl
  dsimp only [Profile.shortPlan]
  rw [move,Tensor.blocks_length,L.rightPlan_length]

end MSSC.RAM.Flow.LetterK.Spec
