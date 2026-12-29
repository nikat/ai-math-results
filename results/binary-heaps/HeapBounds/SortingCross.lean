import HeapBounds.SortingHigher

/-! Coordinates read from separate positions of a supplied
product law have zero centred cross moment, even for the padded
zero positions to the right of the batch. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation.Concrete Inventory Inventory.Lower
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 15000
set_option Elab.async false

namespace Task


variable {ι α β : Type} (a : Task ι α β) (is : List ι) (f : α → ℝ)

def centred (ys : List α) (j : ℕ) := charge ys j f - a.quote is j f

theorem centred_zero (j : ℕ) :
    (a.product is).eval (fun ys => a.centred is f ys j) = 0 := by
  induction is generalizing j with
  | nil => simp [product,Dist.point,centred,charge,quote]
  | cons i is ih =>
    cases j with
    | zero =>
      simp only [product,Dist.bind,Dist.map,centred,charge,quote,List.getElem?_cons_zero,
        Option.map_some,Option.getD_some,Dist.const,Dist.sub,sub_self]
    | succ j =>
      change (a.law i).eval (fun x =>
        (a.product is).eval (fun ys => a.centred is f ys j)) = 0
      rw [Dist.const,ih]

theorem lower_zero (i j : ℕ) (h : i < j) :
    (a.product is).eval (fun ys => a.centred is f ys i * a.centred is f ys j) = 0 := by
  induction is generalizing i j with
  | nil => simp [product,Dist.point,centred,charge,quote]
  | cons x xs ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        change (a.law x).eval (fun y => (a.product xs).eval
          (fun ys => (f y - (a.law x).eval f) * a.centred xs f ys j)) = 0
        simp only [Dist.mul,a.centred_zero,mul_zero,Dist.const]
      | succ i =>
        change (a.law x).eval (fun _ => (a.product xs).eval
          (fun ys => a.centred xs f ys i * a.centred xs f ys j)) = 0
        rw [Dist.const]
        exact ih i j (by omega)

theorem distinct_zero (i j : ℕ) (h : i ≠ j) :
    (a.product is).eval (fun ys => a.centred is f ys i * a.centred is f ys j) = 0 := by
  rcases lt_or_gt_of_ne h with e|e
  · exact a.lower_zero is f _ _ e
  · simp_rw [mul_comm (a.centred is f _ i)]
    exact a.lower_zero is f _ _ e

theorem bounded (hp : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (ys : List α) (j : ℕ) :
    |a.centred is f ys j| ≤ 1 := by
  have v : charge ys j f ∈ Set.Icc (0:ℝ) 1 := by
    unfold charge
    cases ys[j]? with
    | none => exact ⟨le_rfl,zero_le_one⟩
    | some x => exact hp x
  have w : a.quote is j f ∈ Set.Icc (0:ℝ) 1 := by
    unfold quote
    cases is[j]? with
    | none => exact ⟨le_rfl,zero_le_one⟩
    | some x => exact (a.law x).bounds hp
  simp only [Set.mem_Icc] at *
  unfold centred
  rw [abs_le]
  constructor <;> linarith

end Task
end
end HeapBounds.Upper

#print axioms HeapBounds.Upper.Task.distinct_zero
