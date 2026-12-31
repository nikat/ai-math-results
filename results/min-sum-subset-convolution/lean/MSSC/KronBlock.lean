import MSSC.KronFactor
import MSSC.Profile

/-!
Restrict an integral tensor decomposition to finite alphabets of words.
The same list of rank terms works for every encoding, including repeated
or unused words. Coefficient magnitudes can be bounded by scanning the
three finite matrices once the terms and the encodings have been supplied.
-/
namespace MSSC.Kron

variable {X Y Z : Type} {p q s r b : Nat}

def blockFactor (A : List (Tensor.Term X Y Z b))
    (e₁ : Fin p → Fin b → X) (e₂ : Fin q → Fin b → Y) (e₃ : Fin s → Fin b → Z) :
    Factor p q s A.length where
  left := fun a i => A[a.val].left (e₁ i)
  right := fun a j => A[a.val].right (e₂ j)
  out := fun k a => A[a.val].output (e₃ k)

def blockTensor (T : X → Y → Z → Int)
    (e₁ : Fin p → Fin b → X) (e₂ : Fin q → Fin b → Y) (e₃ : Fin s → Fin b → Z) :
    Tensor3 p q s :=
  fun i j k => Tensor.product b fun a => T (e₁ i a) (e₂ j a) (e₃ k a)

private theorem sigma_list {α : Type} (A : List α) (f : α → Int) :
    sigma A.length (fun a => f A[a.val]) = (A.map f).sum := by
  have h := List.map_ofFn (f := fun a : Fin A.length => A[a.val]) (g := f)
  rw [List.ofFn_getElem] at h
  exact congrArg List.sum h.symm

theorem blockFactor_exact {T : X → Y → Z → Int} {A : List (Tensor.Term X Y Z b)}
    (ok : Tensor.Represents T A)
    (e₁ : Fin p → Fin b → X) (e₂ : Fin q → Fin b → Y) (e₃ : Fin s → Fin b → Z) :
    (blockFactor A e₁ e₂ e₃).Exact (blockTensor T e₁ e₂ e₃) := by
  intro i j k
  exact (sigma_list A (fun t => t.entry (e₁ i) (e₂ j) (e₃ k))).trans
    (ok (e₁ i) (e₂ j) (e₃ k))

def ExactForAll (T : X → Y → Z → Int) (A : List (Tensor.Term X Y Z b)) : Prop :=
  ∀ {p q s : Nat} (e₁ : Fin p → Fin b → X) (e₂ : Fin q → Fin b → Y)
    (e₃ : Fin s → Fin b → Z), (blockFactor A e₁ e₂ e₃).Exact (blockTensor T e₁ e₂ e₃)

/-- Conditional on RankInput, choose the block once, before specifying
any alphabets. Its powers and the fixed short remainders also work for
all encodings. This supplies no numerical onset for the rank bound. -/
theorem fixed_block {T : X → Y → Z → Int} {first : List (Tensor.Term X Y Z 1)}
    (ok : Tensor.Represents T first) (rank : Profile.RankInput T) :
    ∃ (b : Nat) (hb : 0 < b) (A : List (Tensor.Term X Y Z b)),
      Tensor.Represents T A ∧ A.length ≤ (2^Profile.budgetBits)^b ∧ ExactForAll T A ∧
      ∀ m : Nat, let D := fun i : Fin b => Profile.shortPlan first i.val
                 ExactForAll T (Tensor.assemble hb A D m) ∧
                 (Tensor.assemble hb A D m).length ≤
                    Tensor.remainderCap D * (2^Profile.budgetBits)^m := by
  obtain ⟨b,hb,A,hA,len,all⟩ := Profile.uniformBlock T ok rank
  refine ⟨b,hb,A,hA,len,fun e₁ e₂ e₃ => blockFactor_exact hA e₁ e₂ e₃,?_⟩
  intro m
  exact ⟨fun e₁ e₂ e₃ => blockFactor_exact (all m).1 e₁ e₂ e₃, (all m).2⟩

private def finMax {n : Nat} (f : Fin n → Nat) : Nat :=
  (0 :: List.ofFn f).max (by simp)

private theorem le_finMax {n : Nat} (f : Fin n → Nat) (i : Fin n) : f i ≤ finMax f :=
  List.le_max_of_mem (List.mem_cons_of_mem 0 (List.mem_ofFn.mpr ⟨i,rfl⟩))

private def matrixMax (M : Matrix p q) : Nat :=
  finMax fun i => finMax fun j => (M i j).natAbs

private theorem le_matrixMax (M : Matrix p q) (i : Fin q) (j : Fin p) :
    (M i j).natAbs ≤ matrixMax M :=
  Nat.le_trans (le_finMax (fun a => (M i a).natAbs) j)
    (le_finMax (fun a => finMax fun b => (M a b).natAbs) i)

namespace Factor

/-- Empty axes and the all-zero factor have a well-defined bound. -/
def coeffBits (F : Factor p q s r) : Nat :=
  (max (matrixMax F.left) (max (matrixMax F.right) (matrixMax F.out))).log2 + 1

theorem coeffBits_spec (F : Factor p q s r) :
    (∀ i j, (F.left i j).natAbs ≤ 2^F.coeffBits) ∧
    (∀ i j, (F.right i j).natAbs ≤ 2^F.coeffBits) ∧
    (∀ i j, (F.out i j).natAbs ≤ 2^F.coeffBits) := by
  have limit : max (matrixMax F.left) (max (matrixMax F.right) (matrixMax F.out))
      ≤ 2^F.coeffBits := Nat.le_of_lt Nat.lt_log2_self
  have rows := Nat.le_trans (Nat.le_max_right ..) limit
  exact ⟨fun i j => Nat.le_trans (le_matrixMax _ i j) (Nat.le_trans (Nat.le_max_left ..) limit),
         fun i j => Nat.le_trans (le_matrixMax _ i j) (Nat.le_trans (Nat.le_max_left ..) rows),
         fun i j => Nat.le_trans (le_matrixMax _ i j) (Nat.le_trans (Nat.le_max_right ..) rows)⟩

theorem coefficients (F : Factor p q s r) :
    ∃ k : Nat, (∀ i j, (F.left i j).natAbs ≤ 2^k) ∧
      (∀ i j, (F.right i j).natAbs ≤ 2^k) ∧ (∀ i j, (F.out i j).natAbs ≤ 2^k) :=
  ⟨F.coeffBits, F.coeffBits_spec⟩

end Factor
end MSSC.Kron
