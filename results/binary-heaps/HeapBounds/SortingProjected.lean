import HeapBounds.SortingCross

/-! The initial history can determine every position in the list.
The only hypothesis is the product law for the marked list given
the chosen jobs. Zero terms are used outside the valid heights. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation.Concrete Inventory Inventory.Lower
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 15000
set_option Elab.async false

namespace Task


variable {ι β : ℕ → Type} {α : Type} (a : ∀ k, Task (ι k) α (β k))
    (jobs : ∀ k, Sample k → List (ι k)) (ys : ∀ k, Sample k → List α)


def Projected (k : ℕ) : Prop :=
  ∀ f : List (ι k) → List α → ℝ,
    avg (fun s => f (jobs k s) (ys k s)) =
      avg (fun s => ((a k).product (jobs k s)).eval (f (jobs k s)))

variable (f : α → ℝ)

def residual (k : ℕ) (s : Sample k) (j : Fin (2^k)) :=
  (a k).centred (jobs k s) f (ys k s) j

theorem cross {k : ℕ} (h : Projected a jobs ys k) (i j : Fin (2^k)) (hne : i ≠ j) :
    avg (fun s => residual a jobs ys f k s i * residual a jobs ys f k s j) = 0 := by
  unfold residual
  rw [h (fun is zs => (a k).centred is f zs i * (a k).centred is f zs j)]
  simp only [distinct_zero _ _ _ _ _ (show i.val ≠ j.val from fun e => hne (Fin.ext e)),avg_const]

variable (hp : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)

def noise (hp : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) : Noise where
  term k i s := if Projected a jobs ys k then 32 * residual a jobs ys f k s i else 0
  bound := 32
  bounded k i s := by
    split
    · rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 32)]
      exact mul_le_of_le_one_right (by norm_num) (bounded _ _ _ hp _ _)
    · simp
  centered k i := by
    by_cases e : Projected a jobs ys k
    · simp only [e,ite_true,avg_scale,residual]
      rw [e (fun is zs => (a k).centred is f zs i)]
      simp only [centred_zero,avg_const,mul_zero]
    · simp [e,avg_const]
  off k i j h := by
    by_cases e : Projected a jobs ys k
    · simp only [e,ite_true]
      let r := residual a jobs ys f k
      have q (s) : 32 * r s i * (32 * r s j) = (32*32) * (r s i * r s j) := by ring
      change avg (fun s => 32 * r s i * (32 * r s j)) ≤ 0
      simp only [q,avg_scale,r,cross a jobs ys f e i j h,mul_zero,le_refl]
    · simp [e,avg_const]

theorem noise_price {k : ℕ} (h : Projected a jobs ys k) (s : Sample k) :
    (noise a jobs ys f hp).value k s = 32 * (∑ i, residual a jobs ys f k s i) / (2:ℝ)^k := by
  simp only [Noise.value,noise,h,ite_true,mul_sum]


end Task
end
end HeapBounds.Upper

#print axioms HeapBounds.Upper.Task.noise
