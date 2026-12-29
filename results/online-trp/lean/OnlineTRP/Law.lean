module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! Finite averaging witnesses for the return time of a phase. -/

@[expose] public section
noncomputable section

namespace OnlineTRP

/-- A probability vector supported on the admissible interval of cut parameters. -/
structure Law (ι : Type*) [Fintype ι] where
  u : ι → ℝ
  p : ι → ℝ
  lo : ∀ i, 1/2 ≤ u i
  hi : ∀ i, u i ≤ 1
  pos : ∀ i, 0 ≤ p i
  mass : (∑ i, p i) = 1

namespace Law

variable {ι : Type*} [Fintype ι] (l : Law ι)

def avg (f : ℝ → ℝ) : ℝ := ∑ i, l.p i * f (l.u i)

/-- Cumulative mass, including the atom at the threshold. -/
def F (z : ℝ) : ℝ := l.avg (fun u => if u ≤ z then 1 else 0)

/-- Truncated first moment of twice the cut parameter. -/
def L (z : ℝ) : ℝ := l.avg (fun u => if u ≤ z then 2*u else 0)

@[simp]
theorem avg_const (a : ℝ) : l.avg (fun _ => a) = a := by
  unfold avg
  rw [← Finset.sum_mul, l.mass, one_mul]

theorem avg_add (f g : ℝ → ℝ) :
    l.avg (fun u => f u + g u) = l.avg f + l.avg g := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem avg_sub (f g : ℝ → ℝ) :
    l.avg (fun u => f u - g u) = l.avg f - l.avg g := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

theorem avg_mul (a : ℝ) (f : ℝ → ℝ) :
    l.avg (fun u => a * f u) = a * l.avg f := by
  unfold avg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_congr {f g : ℝ → ℝ}
    (h : ∀ u, 1/2 ≤ u → u ≤ 1 → f u = g u) :
    l.avg f = l.avg g := by
  exact Finset.sum_congr rfl fun i _ => congrArg (l.p i * ·) (h _ (l.lo i) (l.hi i))

theorem avg_mono {f g : ℝ → ℝ}
    (h : ∀ u, 1/2 ≤ u → u ≤ 1 → f u ≤ g u) :
    l.avg f ≤ l.avg g := by
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h _ (l.lo i) (l.hi i)) (l.pos i)

theorem avg_nonneg {f : ℝ → ℝ}
    (h : ∀ u, 1/2 ≤ u → u ≤ 1 → 0 ≤ f u) : 0 ≤ l.avg f := by
  rw [← l.avg_const 0]
  exact l.avg_mono h

/-- Pointwise interpolation with nonnegative coefficients preserves a nonnegative mean. -/
theorem avg_mix {a b w : ℝ} {f g h : ℝ → ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 < w)
    (hf : 0 ≤ l.avg f) (hg : 0 ≤ l.avg g)
    (hp : ∀ u, 1/2 ≤ u → u ≤ 1 → a * f u + b * g u ≤ w * h u) :
    0 ≤ l.avg h := by
  have hs := l.avg_mono (f := fun u => a * f u + b * g u) (g := fun u => w * h u) hp
  rw [l.avg_add, l.avg_mul, l.avg_mul, l.avg_mul] at hs
  exact nonneg_of_mul_nonneg_right
    (le_trans (add_nonneg (mul_nonneg ha hf) (mul_nonneg hb hg)) hs) hw

end Law
end OnlineTRP

