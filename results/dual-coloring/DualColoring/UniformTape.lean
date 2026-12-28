import DualColoring.UniformAddress

/-!
# Word addresses for the input matrix and the random tape

For a legal edge (v,u), the triangular index calculation is exact,
including the subtraction. On a complete tape the indexed access
succeeds. A draw already in the field range is returned unchanged.
The graph reader normalizes its endpoints before indexing the matrix.
-/

namespace DualColoring.Uniform

variable {n k N u v i j : Nat}

theorem input_extent (n k : Nat) : n*n < 2^width n k := by
  have h := ranges n k
  have one := Nat.one_le_pow k 2 (by decide)
  dsimp only at h
  omega

theorem tag_index_lt (hu : u < v) (hv : v < N) (hn : N ≤ n) :
    (v*v-v)/2 + u < n*n := by
  have small := Nat.lt_of_lt_of_le hv hn
  have square := Nat.mul_lt_mul_of_lt_of_lt small small
  have pos := Nat.le_mul_of_pos_left v (Nat.zero_lt_of_lt hu)
  omega

theorem tag_offset (hu : u < v) (hv : v < N) (hn : N ≤ n) :
    (v*v-v)/2 + u < 2^width n k :=
  Nat.lt_trans (tag_index_lt hu hv hn) (input_extent n k)

/-- All intermediate values of the triangular offset calculation fit.
The lower bound on the product excludes subtraction underflow. -/
theorem tag_intermediates (hu : u < v) (hv : v < N) (hn : N ≤ n) :
    v ≤ v*v ∧ v*v < 2^width n k ∧ v*v-v < 2^width n k ∧
    (v*v-v)/2 < 2^width n k ∧ (v*v-v)/2 + u < 2^width n k := by
  have small := Nat.lt_of_lt_of_le hv hn
  have square := Nat.lt_trans (Nat.mul_lt_mul_of_lt_of_lt small small) (input_extent n k)
  have pos := Nat.le_mul_of_pos_left v (Nat.zero_lt_of_lt hu)
  have last := tag_offset (k := k) hu hv hn
  omega

theorem tag_access {xs : Vec} (full : xs.size = n*n)
    (hu : u < v) (hv : v < N) (hn : N ≤ n) : (v*v-v)/2 + u < xs.size := by
  rw [full]
  exact tag_index_lt hu hv hn

theorem directTag_full (q z : Nat) {xs : Vec} (full : xs.size = n*n)
    (hu : u < v) (hv : v < N) (hn : N ≤ n) :
    (directTag q z N xs v u).val = xs[(v*v-v)/2+u]'(tag_access full hu hv hn) % q := by
  rw [directTag, tick_val, if_pos ⟨hu,hv⟩, Array.getElem?_eq_getElem (tag_access full hu hv hn)]
  rfl

theorem directTag_valid {q : Nat} (z : Nat) {xs : Vec} (full : xs.size = n*n)
    (valid : ∀ x ∈ xs, x < q) (hu : u < v) (hv : v < N) (hn : N ≤ n) :
    (directTag q z N xs v u).val = xs[(v*v-v)/2+u]'(tag_access full hu hv hn) ∧
    (directTag q z N xs v u).val < q := by
  have h := valid _ (Array.getElem_mem (tag_access full hu hv hn))
  rw [directTag_full q z full hu hv hn, Nat.mod_eq_of_lt h]
  exact ⟨rfl,h⟩

theorem tape_word {xs : Vec} (valid : ∀ x ∈ xs, x < (generate n).1.tab.q)
    {x : Nat} (mem : x ∈ xs) : x < 2^width n k := by
  let q := (generate n).1.tab.q
  have h : 2*(n*n) + 2*q^2 + 2^k < 2^width n k := ranges n k
  have hq : q ≤ q^2 := Nat.le_pow (by decide)
  have one := Nat.one_le_pow k 2 (by decide)
  have hx : x < q := valid x mem
  omega

theorem matrix_offset (hi : i < n) (hj : j < n) : i*n + j < 2^width n k :=
  Nat.lt_trans (address_bound hi hj) (input_extent n k)

theorem matrix_intermediates (hi : i < n) (hj : j < n) :
    min i j * n < 2^width n k ∧ min i j * n + max i j < 2^width n k := by
  have last := matrix_offset (k := k) (i := min i j) (j := max i j) (n := n)
    (by omega) (by omega)
  omega

theorem matrix_access {a : Array Bool} (full : a.size = n*n)
    (hi : i < n) (hj : j < n) : min i j * n + max i j < a.size := by
  rw [full]
  exact address_bound (by omega) (by omega)

theorem graph_full {a : Array Bool} (full : a.size = n*n)
    (hi : i < n) (hj : j < n) (ne : i ≠ j) :
    (graph n a).adj i j = a[min i j * n + max i j]'(matrix_access full hi hj) := by
  simp only [graph, if_pos (show i < n ∧ j < n ∧ i ≠ j from ⟨hi,hj,ne⟩),
    Array.getElem?_eq_getElem (matrix_access full hi hj), Option.getD_some]

end DualColoring.Uniform
