module

public import ChainRecovery.Core

/-!
# A bound on the number of single tests from rectangular counts
-/

@[expose] public section
noncomputable section

open Finset

namespace ChainRecovery

variable {n : ℕ}

/-- Number of entries of a zero-one matrix in a rectangle. -/
def rect (M : Matrix n) (A B : Row n) : ℝ :=
  ∑ i ∈ A, ((M i ∩ B).card : ℝ)

def edges (M : Matrix n) : ℝ := ∑ i, ((M i).card : ℝ)

def arc (M : Matrix n) (i j : Fin n) : ℝ := if j ∈ M i then 1 else 0

theorem arc_sum (M : Matrix n) (i : Fin n) :
    ∑ j, arc M i j = ((M i).card : ℝ) := by simp [arc]

def incoming (M : Matrix n) (k : Fin n) : Row n := univ.filter fun i => k ∈ M i

@[simp] theorem mem_incoming (M : Matrix n) (i k : Fin n) :
    i ∈ incoming M k ↔ k ∈ M i := by simp [incoming]

def triangles (M : Matrix n) : ℝ := ∑ i, rect M (M i) (M i)

theorem rect_expand (M : Matrix n) (A B : Row n) :
    rect M A B = ∑ i ∈ A, ∑ j ∈ B, arc M i j := by
  simp [rect, arc, inter_comm]

theorem rect_rows (M A B : Matrix n) (i : Fin n) :
    rect M (A i) (B i) = ∑ j, ∑ k, arc A i j * arc B i k * arc M j k := by
  simp [rect_expand, arc, mul_ite, Finset.sum_ite_mem, inter_comm]

theorem rect_cols (M A B : Matrix n) (k : Fin n) :
    rect A (incoming B k) (incoming M k) =
    ∑ i, ∑ j, arc A i j * arc B i k * arc M j k := by
  simp only [rect_expand, incoming, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : k ∈ B i <;> simp [arc, h, mul_ite]

theorem switch_vertex (M A B : Matrix n) :
    ∑ i, rect M (A i) (B i) = ∑ k, rect A (incoming B k) (incoming M k) := by
  conv_lhs => simp only [rect_rows]
  conv_rhs => simp only [rect_cols]
  rw [sum_comm (f := fun k i => ∑ j, arc A i j * arc B i k * arc M j k)]
  exact sum_congr rfl fun _ _ => sum_comm

/-- A test at (i,k) is omitted whenever a current consequence j of i already
implies k. Only the true matrix X occurs in the exclusion. -/
def Skips (P X : Matrix n) : Prop :=
  ∀ i, ∀ k ∈ P i, ∀ j ∈ X i, k ∉ X j

/-- Apply the rectangle inequality twice, first to rows and then to columns. -/
theorem few_triangles {P X : Matrix n} {L e : ℝ} (hL : 0 ≤ L) (h : Skips P X)
    (hr : ∀ A B, rect P A B ≤ L * rect X A B + e) :
    triangles P ≤ (L+1) * n * e := by
  have hz (k : Fin n) : rect X (incoming P k) (incoming X k) = 0 := by
    rw [rect_expand]
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    exact ite_eq_right (fun hh => h i k ((mem_incoming _ _ _).mp hi) j hh
      ((mem_incoming _ _ _).mp hj))
  have cols : (∑ k, rect P (incoming P k) (incoming X k)) ≤ n * e := by
    calc
      _ ≤ ∑ _ : Fin n, e := by
        apply sum_le_sum
        intro k _
        simpa only [hz, mul_zero, zero_add] using hr (incoming P k) (incoming X k)
      _ = _ := by simp
  calc
    _ ≤ ∑ i, (L * rect X (P i) (P i) + e) := sum_le_sum (fun i _ => hr _ _)
    _ = L * (∑ k, rect P (incoming P k) (incoming X k)) + n * e := by
      rw [sum_add_distrib, ← mul_sum, switch_vertex]
      simp
    _ ≤ L * (n * e) + n * e := by gcongr
    _ = _ := by ring

def degree (P : Matrix n) (i : Fin n) : ℝ := ∑ j, (arc P i j + arc P j i)

theorem total_degree (P : Matrix n) : ∑ i, degree P i = 2 * edges P := by
  simp only [degree, sum_add_distrib]
  rw [sum_comm (f := fun i j => arc P j i)]
  simp [arc_sum, edges, two_mul]

theorem square_degree (P : Matrix n) :
    ∑ i, ∑ j, arc P i j * (degree P i + degree P j) =
    ∑ i, (degree P i)^2 := by
  simp only [mul_add, sum_add_distrib]
  rw [sum_comm (f := fun i j => arc P i j * degree P j), ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  simp_rw [← add_mul]
  rw [← sum_mul, ← degree, sq]

private theorem triangle_sum (P : Matrix n) :
    ∑ i, ∑ j, ∑ k,
      (arc P i j * arc P i k * arc P j k +
       arc P i k * arc P i j * arc P k j +
       arc P k i * arc P k j * arc P i j) = 3 * triangles P := by
  have aux (f : Fin n → Fin n → Fin n → ℝ) :
      (∑ i, ∑ j, ∑ k, f k i j) = ∑ i, ∑ j, ∑ k, f i j k := by
    rw [sum_comm (f := fun i j => ∑ k, f i j k)]
    exact sum_congr rfl fun _ _ => sum_comm
  let f := fun i j k => arc P i j * arc P i k * arc P j k
  have h1 : (∑ i, ∑ j, ∑ k, f i k j) = ∑ i, ∑ j, ∑ k, f i j k :=
    sum_congr rfl fun _ _ => sum_comm
  simp only [sum_add_distrib, triangles, rect_rows]
  rw [h1, aux f]
  ring

private theorem common_neighbors {P : Matrix n} (ho : ∀ i, ∀ j ∈ P i, j < i) (i j k : Fin n) :
    arc P i j * ((arc P i k + arc P k i) + (arc P j k + arc P k j)) ≤
      arc P i j +
      (arc P i j * arc P i k * arc P j k +
       arc P i k * arc P i j * arc P k j +
       arc P k i * arc P k j * arc P i j) := by
  by_cases h : j ∈ P i
  · have ha (x y) : arc P x y + arc P y x ≤ 1 := by
      by_cases h₁ : y ∈ P x
      · have h₂ : x ∉ P y := fun h₂ => (ho x y h₁).not_ge (ho y x h₂).le
        simp [arc,h₁,h₂]
      · simp only [arc, ite_eq_right h₁, zero_add]
        split <;> norm_num
    have hz : arc P k i * arc P j k = 0 := by
      by_cases h₁ : i ∈ P k
      · have h₂ : k ∉ P j := fun h₂ => (ho i j h).not_ge ((ho k i h₁).trans (ho j k h₂)).le
        simp [arc,h₂]
      · simp [arc,h₁]
    rw [show arc P i j = 1 by simp [arc,h]]
    nlinarith [mul_nonneg (sub_nonneg.mpr (ha i k)) (sub_nonneg.mpr (ha j k))]
  · simp [arc, h]

theorem square_le {P : Matrix n} (ho : ∀ i, ∀ j ∈ P i, j < i) :
    ∑ i, (degree P i)^2 ≤ n * edges P + 3 * triangles P := by
  rw [← square_degree, ← triangle_sum]
  have he : (n : ℝ) * edges P = ∑ i, ∑ j, ∑ _ : Fin n, arc P i j := by
    simp [edges, ← mul_sum, arc_sum]
  rw [he, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [degree, degree, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
  exact sum_le_sum (fun k _ => common_neighbors ho i j k)

theorem cauchy_degree (P : Matrix n) :
    4 * edges P ^ 2 ≤ (n : ℝ) * ∑ i, (degree P i)^2 := by
  have h : 0 ≤ ∑ i, ∑ j, (degree P i - degree P j)^2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hx : ∑ i, ∑ j, (degree P i - degree P j)^2 =
      2*n*(∑ i,(degree P i)^2) - 2*(∑ i,degree P i)^2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← sum_mul]
    ring
  rw [hx, total_degree] at h
  linarith

theorem edge_bound {P X : Matrix n} {L e : ℝ} (hL : 0 ≤ L) (he : 0 ≤ e)
    (ho : ∀ i, ∀ j ∈ P i, j < i) (h : Skips P X)
    (hr : ∀ A B, rect P A B ≤ L * rect X A B + e) :
    edges P ≤ (n : ℝ)^2 / 4 + 3*(L+1)*e := by
  have h₁ := cauchy_degree P
  have h₂ := square_le ho
  have h₃ := few_triangles hL h hr
  have h₄ : 4 * edges P ^ 2 ≤ (n : ℝ)^2 * (edges P + 3 * (L+1)*e) := by
    apply h₁.trans
    calc
      _ ≤ (n : ℝ) * (n * edges P + 3 * ((L + 1) * n * e)) := by
        exact mul_le_mul_of_nonneg_left (h₂.trans (by gcongr)) (by positivity)
      _ = _ := by ring
  set r := 3 * (L+1) * e
  have hr0 : 0 ≤ r := by unfold r; positivity
  by_contra! hlt
  have hp : 0 < edges P := lt_of_le_of_lt (by positivity) hlt
  nlinarith [mul_pos hp (sub_pos.mpr hlt),
    mul_nonneg hr0 (sub_nonneg.mpr hlt.le)]

end ChainRecovery
