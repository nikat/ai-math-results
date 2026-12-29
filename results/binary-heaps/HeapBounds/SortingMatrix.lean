import HeapBounds.SortingShares

/-! An ordinary pair uses two entries in the symmetric matrix. In
particular the diagonal contains twice the number of equal pairs.
The unused part of every row is bounded for every input size. -/
namespace HeapBounds.Inventory.Lower.Sorting
open Filter Topology Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false

def cell (diag : Bool) (x y d : ℕ) :=
  if diag then 2 * (x*y/(2*d)) else portion x y d

theorem cell_bounds (diag : Bool) (x y d : ℕ) :
    (cell diag x y d:ℝ) ≤ (x:ℝ)*y/d ∧ (x:ℝ)*y/d ≤ cell diag x y d + 2 := by
  have a := floor_bound x y d
  have b := floor_bound x y (2*d)
  have e : (x:ℝ)*y/((2*d:ℕ):ℝ) = (x:ℝ)*y/d/2 := by
    push_cast
    rw [div_div,mul_comm (d:ℝ)]
  rw [e] at b
  unfold portion at a b
  cases diag <;> simp only [cell,portion,Bool.false_eq_true,↓reduceIte] <;> push_cast <;>
    constructor <;> linarith

theorem cell_error (b : Bool) (x y d : ℕ) :
    |(cell b x y d:ℝ) - (x:ℝ)*y/d| ≤ 2 := by
  obtain ⟨l,r⟩ := cell_bounds b x y d
  rw [abs_le]
  constructor <;> linarith

variable {α : Type} [Fintype α] [DecidableEq α]

def matrix (ordinary : Bool) (A B : Batch α) (i j : α) : Raw := fun k s =>
  cell (ordinary && decide (i=j)) (A i k s) (B j k s) (total B k s)

theorem symmetric (A : Batch α) (i j : α) : matrix true A A i j = matrix true A A j i := by
  funext k s
  simp only [matrix,cell,portion,eq_comm (a:=i) (b:=j),mul_comm (A i k s)]

theorem diagonal (A : Batch α) (i : α) (k : ℕ) (s : Sample k) :
    matrix true A A i i k s = 2 * (A i k s ^ 2 / (2*total A k s)) := by
  simp [matrix,cell,sq]

theorem transpose (A B : Batch α) (eq : total A = total B) (i j : α) :
    matrix false A B i j = matrix false B A j i := by
  funext k s
  simp [matrix,cell,portion,eq,mul_comm (A i k s)]

def row (b : Bool) (A B : Batch α) (i : α) : Raw := fun k s =>
  ∑ j, matrix b A B i j k s

theorem row_budget (b : Bool) (A B : Batch α) (eq : total A = total B)
    (i : α) (k : ℕ) (s : Sample k) :
    row b A B i k s ≤ A i k s ∧ A i k s ≤ row b A B i k s + Fintype.card α * 2 := by
  have z : (∑ j, (A i k s:ℝ)*B j k s/total B k s) = A i k s := by
    simp only [div_eq_mul_inv,← sum_mul,← mul_sum]
    rw [← Nat.cast_sum,← div_eq_mul_inv]
    change (A i k s:ℝ) * total B k s / total B k s = _
    by_cases h : total B k s = 0
    · have m := member_bound A i k s
      rw [eq,h] at m
      simp [Nat.eq_zero_of_le_zero m]
    exact mul_div_cancel_right₀ _ (by exact_mod_cast h)
  have g (j : α) := cell_bounds (b && decide (i=j)) (A i k s) (B j k s) (total B k s)
  have e : (row b A B i k s:ℝ) = ∑ j, (matrix b A B i j k s:ℝ) := by
    simp [row]
  constructor
  · have a : (row b A B i k s:ℝ) ≤ A i k s := by
      rw [e]
      exact (sum_le_sum fun j _ => (g j).1).trans_eq z
    exact_mod_cast a
  · have a : (A i k s:ℝ) ≤ row b A B i k s + (Fintype.card α:ℝ) * 2 := by
      rw [e]
      refine z.symm.trans_le ((sum_le_sum fun j _ => (g j).2).trans_eq ?_)
      rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
      rfl
    exact_mod_cast a

def unused (b : Bool) (A B : Batch α) : Batch α := fun i k s => A i k s - row b A B i k s

theorem unused_bound (b : Bool) (A B : Batch α) (eq : total A = total B)
    (k : ℕ) (s : Sample k) :
    total (unused b A B) k s ≤ Fintype.card α * (Fintype.card α * 2) := by
  unfold total
  have a (i : α) : unused b A B i k s ≤ Fintype.card α * 2 := by
    have e := (row_budget b A B eq i k s).2
    unfold unused
    omega
  exact (sum_le_sum fun i _ => a i).trans_eq (by simp)

theorem matrix_forecast {A B : Batch α} {x y d : ℝ} (b : Bool) (i j : α)
    (bound : ∀ k s, total A k s ≤ 2^k/32) (ha : Forecast (norm (A i)) x)
    (hb : Forecast (norm (B j)) y) (hd : Forecast (norm (total B)) d) (pos : 0 < d) :
    Forecast (norm (matrix b A B i j)) (x*y/d) := by
  have f := ha.quota hb hd pos (fun k s => ⟨by unfold norm units; positivity,
    norm_one ((member_bound A i k s).trans (bound k s)),
    by unfold norm units; positivity,norm_le k (member_bound B j k s)⟩)
  exact deterministic_round f (C:=32*2) fun k s => unit_error _ _ _ _ k 2 (cell_error _ _ _ _)

end
end HeapBounds.Inventory.Lower.Sorting
