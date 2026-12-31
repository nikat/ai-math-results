import MSSC.KronGrouped

/-! An explicit one-copy factorization for every finite integer tensor.
Each input pair contributes one rank term, including pairs whose output
vector is zero. -/
namespace MSSC.Kron
variable {p q s : Nat}

def basisTerm (T : Tensor3 p q s) (i : Fin p) (j : Fin q) :
    Tensor.Term (Fin p) (Fin q) (Fin s) 1 where
  left x := if i = x 0 then 1 else 0
  right y := if j = y 0 then 1 else 0
  output z := T i j (z 0)

def trivialPlan (T : Tensor3 p q s) : Plan p q s 1 :=
  (List.finRange p).flatMap fun i => (List.finRange q).map (basisTerm T i)

theorem trivialPlan_length (T : Tensor3 p q s) : (trivialPlan T).length = p*q := by
  simp only [trivialPlan,List.length_flatMap,List.length_map,List.length_finRange,
    List.map_const',List.sum_replicate_nat]

private theorem flat_sum {α : Type} (xs : List α) (f : α → List Int) :
    (xs.flatMap f).sum = (xs.map (fun x => (f x).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.sum_append,ih,List.map_cons,List.sum_cons]

theorem trivialPlan_correct (T : Tensor3 p q s) : Tensor.Represents T (trivialPlan T) := by
  intro x y z
  rw [trivialPlan,List.map_flatMap,flat_sum]
  simp only [List.finRange,List.map_ofFn,Function.comp_def]
  change sigma p (fun i => sigma q (fun j => (basisTerm T i j).entry x y z)) = _
  have row (i : Fin p) : sigma q (fun j => (basisTerm T i j).entry x y z) =
      (if i = x 0 then 1 else 0) * T i (y 0) (z 0) := by
    rw [sigma_single (y 0)]
    · simp [basisTerm,Tensor.Term.entry]
    · intro j ne
      simp [basisTerm,Tensor.Term.entry,ne]
  simp only [row]
  rw [sigma_single (x 0)]
  · change (if x 0 = x 0 then (1 : Int) else 0) * T (x 0) (y 0) (z 0) =
      1 * T (x 0) (y 0) (z 0)
    rw [ite_eq_left rfl]
  · intro i ne
    simp [ne]

theorem budget (T : Tensor3 p q s) {B : Nat} (h : p*q ≤ B) :
    (trivialPlan T).length ≤ B^1 := by
  rw [trivialPlan_length,Nat.pow_one]
  exact h

end MSSC.Kron
