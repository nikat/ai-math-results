import MSSC.DonorSuffix

/-! A concrete tensor for the case with no labelled blocks. The
prefix row and the right prefix select the two input lists.
The number of scalar letters can be chosen for suffix padding. -/
namespace MSSC.RAM.Flow.DonorK
open Covering Covering.Bundle Mixed ExactFilter

variable {n : Nat} (p : Part n) (β k : Nat) (f g h : Table n) (i V : Nat)
    (l : Join.Label n) (γ : Mask.Addr (p.stage i).D.bits)
open Kron

variable {w d m : Nat} (loc : Fin d → Fin w → Option (Fin n)) (A B : Nat)

def unitTensor : Tensor3 1 1 1 := fun _ _ _ => 1

def emptyWord (m : Nat) : Word 1 m := fun _ => 0

theorem unit_product (m : Nat) :
    Tensor.product m (fun _ => (1 : Int)) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Tensor.product,ih,Int.mul_one]

def agrees (F : Fin n → Bool) (E : Index n) (v : Fin n → Bool) :=
  (List.finRange n).all fun j => !F j || bitsOf E j == v j

theorem agrees_iff (F : Fin n → Bool) (E : Index n) (v : Fin n → Bool) :
    agrees F E v = true ↔ ∀ j, F j = true → bitsOf E j = v j := by
  simp only [agrees,List.all_eq_true,List.mem_finRange,forall_const,Bool.or_eq_true,beq_iff_eq]
  apply forall_congr'
  intro j
  cases F j <;> simp

def leftOK (x : Source (p.stage i).D) :=
  (p.stage i).D.valid x.2 && agrees p.field x.2
    (pivotBit (p.stage i).D (Mask.translate γ x.1) l) &&
    decide (suffixWeight (pack loc x.2) = A)

def rightOK (y : Index n) :=
  agrees p.field y (bitsOf l.2) && decide (suffixWeight (pack loc y) = B)

def scalar (m : Nat) : Inputs (p.stage i).D 1 1 w d m where
  xs := ((addresses (p.stage i).D.bits).flatMap fun a =>
    (List.finRange (2^n)).map (Prod.mk a)).filter (leftOK p i l γ loc A)
  ys := p.plan.js.filter (rightOK p l loc B)
  A := fun _ => emptyWord m
  B := fun _ => emptyWord m
  U := fun x => pack loc x.2
  W := pack loc
  left := List.filter_sublist.nodup
    (product_nodup (addresses_nodup _) (List.nodup_finRange _))
  right := List.filter_sublist.nodup p.plan.hj

theorem scalar_left (x : Source (p.stage i).D) :
    x ∈ (scalar p i l γ loc A B m).xs ↔ (p.stage i).D.valid x.2 = true ∧
      (∀ j, p.field j = true →
        bitsOf x.2 j = pivotBit (p.stage i).D (Mask.translate γ x.1) l j) ∧
      suffixWeight (pack loc x.2) = A := by
  simp only [scalar,List.mem_filter,leftOK,Bool.and_eq_true,agrees_iff,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.2.1.1,h.2.1.2,h.2.2⟩,fun h =>
    ⟨List.mem_flatMap.mpr ⟨x.1,all_addresses _,List.mem_map.mpr ⟨x.2,List.mem_finRange _,rfl⟩⟩,
      ⟨h.1,h.2.1⟩,h.2.2⟩⟩

theorem scalar_right (y : Index n) :
    y ∈ (scalar p i l γ loc A B m).ys ↔ y ∈ p.plan.js ∧
      (∀ j, p.field j = true → bitsOf y j = bitsOf l.2 j) ∧
      suffixWeight (pack loc y) = B := by
  simp only [scalar,List.mem_filter,rightOK,Bool.and_eq_true,agrees_iff,decide_eq_true_eq]

def Ordinary (F : Fin n → Bool) :=
  ∀ j, (∃ u k, loc u k = some j) ↔ F j = false

theorem ordinary_iff (all : Ordinary loc p.field) (x y : Index n) :
    suffixDisjoint (pack loc x) (pack loc y) (pack loc l.1) ↔
      ∀ j, p.field j = false → (bitsOf x j && bitsOf y j) = false ∧
        (bitsOf x j || bitsOf y j) = bitsOf l.1 j := by
  rw [pack_iff]
  unfold Ordinary at all
  simp only [all]

theorem scalar_realizes (m : Nat) (hl : l ∈ p.plan.cellKeys p.field)
    (all : Ordinary loc p.field)
    (sum : suffixWeight (pack loc l.1) = A+B)
    (layer : ∀ y ∈ rights p.plan p.field l, suffixWeight (pack loc y) = B) :
    Realizes p i l γ (scalar p i l γ loc A B m) unitTensor (emptyWord m) (pack loc l.1) := by
  have value (x : Source (p.stage i).D) (y : Index n) :
      (scalar p i l γ loc A B m).value unitTensor (emptyWord m) (pack loc l.1) x y =
        if suffixDisjoint (pack loc x.2) (pack loc y) (pack loc l.1) then 1 else 0 := by
    simp only [Inputs.value,scalar,unitTensor,unit_product]
  refine ⟨?_,?_,?_⟩
  · intro x y h
    have quit := ((ordinary_iff p l loc all x.2 y).mpr h.2.2.2.2).weight
    have pass := (accept_iff p i l γ hl x y).mpr h
    simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at pass
    have atY := layer y pass.1.1
    exact ⟨(scalar_left ..).mpr ⟨h.1,h.2.2.2.1,by omega⟩,
      (scalar_right ..).mpr ⟨h.2.1,h.2.2.1,atY⟩⟩
  · intro x _ y _ h
    rw [value,ite_eq_left ((ordinary_iff p l loc all x.2 y).mpr h.2.2.2.2)]
  · intro x hx y hy h
    obtain ⟨valid,onPart,_⟩ := (scalar_left ..).mp hx
    obtain ⟨mem,right,_⟩ := (scalar_right ..).mp hy
    rw [value,ite_eq_right (fun v => h ⟨valid,mem,right,onPart,(ordinary_iff p l loc all x.2 y).mp v⟩)]

theorem scalar_query (m : Nat) (hl : l ∈ p.plan.cellKeys p.field)
    (all : Ordinary loc p.field)
    (sum : suffixWeight (pack loc l.1) = A+B)
    (layer : ∀ y ∈ rights p.plan p.field l, suffixWeight (pack loc y) = B) :
    query p β k f g h i V l (scalar p i l γ loc A B m) unitTensor (emptyWord m) (pack loc l.1) =
      ↑(denseCount p β k f g h i V l) :=
  query_eq p β k f g h i V l γ _ _ _ _ hl (scalar_realizes p i l γ loc A B m hl all sum layer)

end MSSC.RAM.Flow.DonorK
