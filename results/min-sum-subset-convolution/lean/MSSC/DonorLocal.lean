import MSSC.DonorTensor

/-! One letter represents one labelled block. The first input contains
a mask for every split, so neither input index depends on the split
chosen by the output. Local suffixes cover every suffix slot. -/
namespace MSSC.RAM.Flow.DonorK
open Kron

structure LocalA (slots splits : Nat) where
  row : Nat
  mask : Fin splits → Fin slots → Bool
  first : Fin slots → Bool

structure LocalB (slots : Nat) where
  second : Fin slots → Bool

structure LocalC (slots splits : Nat) where
  row : Nat
  split : Fin splits
  field : Fin slots → Bool
  pivot : Fin slots → Bool
  J : Fin slots → Bool
  need : Nat

structure LocalTensor (a b c slots splits : Nat) where
  A : Fin a → LocalA slots splits
  B : Fin b → LocalB slots
  C : Fin c → LocalC slots splits

namespace LocalTensor
variable {a b c slots splits m : Nat} (T : LocalTensor a b c slots splits)

def Fits (x : Fin a) (y : Fin b) (z : Fin c) : Prop :=
  let X := T.A x
  let Y := T.B y
  let Z := T.C z
  X.row = Z.row ∧
  (List.finRange slots).countP (fun j => Z.field j && X.first j) = Z.need ∧
  (∀ j, Z.field j = true → Y.second j = Z.J j) ∧
  (∀ j, Z.field j = true →
    X.first j = Mask.shiftBit (Z.pivot j) (Z.J j) (X.mask Z.split j)) ∧
  (∀ j, Z.field j = false →
    (X.first j && Y.second j) = false ∧ (X.first j || Y.second j) = true)

instance (x : Fin a) (y : Fin b) (z : Fin c) : Decidable (T.Fits x y z) := by
  unfold Fits
  infer_instance

def tensor : Tensor3 a b c := fun x y z => if T.Fits x y z then 1 else 0

theorem tensor_one (x : Fin a) (y : Fin b) (z : Fin c) :
    T.tensor x y z = 1 ↔ T.Fits x y z := by simp [tensor]

theorem tensor_zero (x : Fin a) (y : Fin b) (z : Fin c) :
    T.tensor x y z = 0 ↔ ¬T.Fits x y z := by simp [tensor]

variable (x : Word a m) (y : Word b m) (z : Word c m)

/-- The empty word has coefficient one. -/
theorem product_eq :
    Tensor.product m (fun j => T.tensor (x j) (y j) (z j)) =
      if ∀ j, T.Fits (x j) (y j) (z j) then 1 else 0 := by
  induction m with
  | zero => simp [Tensor.product]
  | succ m ih =>
    let P := fun j => T.Fits (x j) (y j) (z j)
    have all : (∀ j, P j) ↔ (∀ j : Fin m, P j.castSucc) ∧ P (Fin.last m) :=
      ⟨fun h => ⟨fun j => h _,h _⟩,fun h j => Fin.lastCases (motive:=P) h.2 h.1 j⟩
    rw [Tensor.product,ih (fun j => x j.castSucc) (fun j => y j.castSucc)
      (fun j => z j.castSucc)]
    unfold P at all
    simp only [tensor,all]
    split
    · rename_i h
      simp [h]
    · rename_i h
      rw [Int.zero_mul]
      exact (ite_eq_right (fun r => h r.1)).symm

theorem product_one :
    Tensor.product m (fun j => T.tensor (x j) (y j) (z j)) = 1 ↔
      ∀ j, T.Fits (x j) (y j) (z j) := by rw [T.product_eq]; simp

theorem product_zero :
    Tensor.product m (fun j => T.tensor (x j) (y j) (z j)) = 0 ↔
      ¬∀ j, T.Fits (x j) (y j) (z j) := by rw [T.product_eq]; simp

variable {n w d : Nat} {D : Covering.MapSpec n}

/-- In the fused evaluation, the ordinary suffix is tested separately. -/
theorem value_eq (P : Inputs D a b w d m) (o : Word (2^w) d) (x : Source D) (y : Index n) :
    P.value T.tensor z o x y =
      if suffixDisjoint (P.U x) (P.W y) o ∧
        ∀ j, T.Fits (P.A x j) (P.B y j) (z j) then 1 else 0 := by
  rw [Inputs.value,T.product_eq]
  by_cases h : suffixDisjoint (P.U x) (P.W y) o <;> simp [h]

theorem realizes (p : Covering.Bundle.Part n) (i : Nat) (l : Covering.Join.Label n)
    (γ : Mask.Addr (p.stage i).D.bits) (P : Inputs (p.stage i).D a b w d m)
    (o : Word (2^w) d)
    (cover : ∀ x y, Matches p i l γ x y → x ∈ P.xs ∧ y ∈ P.ys)
    (exactly : ∀ x ∈ P.xs, ∀ y ∈ P.ys, Matches p i l γ x y ↔
      suffixDisjoint (P.U x) (P.W y) o ∧ ∀ j, T.Fits (P.A x j) (P.B y j) (z j)) :
    Realizes p i l γ P T.tensor z o := by
  refine ⟨cover,?_,?_⟩
  · intro x hx y hy h
    rw [T.value_eq,ite_eq_left ((exactly x hx y hy).mp h)]
  · intro x hx y hy h
    rw [T.value_eq,ite_eq_right (fun e => h ((exactly x hx y hy).mpr e))]

end LocalTensor
end MSSC.RAM.Flow.DonorK
