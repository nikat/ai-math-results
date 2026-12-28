import DualColoring.DecisionRAM

/-!
# Matrix input for the uniform algorithm

The row-major input occupies n² cells. The graph reader uses a single
upper-triangular entry after checking both endpoints and the diagonal.
A missing cell returns false, so even an incomplete or asymmetric array
defines a simple undirected graph.
-/

namespace DualColoring.Uniform

def matrix (n : Nat) (G : Graph) : Array Bool :=
  Array.ofFn (fun i : Fin (n*n) => G.adj (i.val/n) (i.val%n))

theorem matrix_size (n : Nat) (G : Graph) : (matrix n G).size = n*n :=
  Array.size_ofFn

def graph (n : Nat) (A : Array Bool) : Graph where
  adj i j :=
    if i < n ∧ j < n ∧ i ≠ j then A[min i j * n + max i j]?.getD false
    else false
  symm i j := by
    rw [Nat.min_comm i j, Nat.max_comm i j]
    split <;> split <;> first | rfl | omega
  loopless i := by simp

theorem address_bound {i j n : Nat} (hi : i < n) (hj : j < n) : i*n+j < n*n := by
  have h : (i+1)*n ≤ n*n := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at h
  omega

theorem matrix_read (G : Graph) {i j n : Nat} (hi : i < n) (hj : j < n) :
    (matrix n G)[i*n+j]? = some (G.adj i j) := by
  rw [matrix, Array.getElem?_ofFn, dif_pos (address_bound hi hj)]
  simp only [Nat.add_comm (i*n) j, Nat.add_mul_div_right j i (Nat.zero_lt_of_lt hi),
    Nat.div_eq_of_lt hj, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem graph_adj (G : Graph) {i j n : Nat} (hi : i < n) (hj : j < n) :
    (graph n (matrix n G)).adj i j = G.adj i j := by
  by_cases h : i = j
  · subst i
    rw [Graph.loopless, G.loopless]
  simp only [graph, if_pos (show i < n ∧ j < n ∧ i ≠ j from ⟨hi,hj,h⟩)]
  by_cases le : i ≤ j
  · rw [Nat.min_eq_left le, Nat.max_eq_right le, matrix_read G hi hj]
    rfl
  · have le' := Nat.le_of_not_ge le
    rw [Nat.min_eq_right le', Nat.max_eq_left le', matrix_read G hj hi, G.symm j i]
    rfl

theorem matrix_colorable (G : Graph) (n r : Nat) :
    (graph n (matrix n G)).Colorable (List.range n) r ↔
      G.Colorable (List.range n) r := by
  constructor
  · rintro ⟨c,proper,distinct⟩
    refine ⟨c,proper,fun i hi j hj h => distinct i hi j hj ?_⟩
    rwa [graph_adj G (List.mem_range.mp hi) (List.mem_range.mp hj)]
  · rintro ⟨c,proper,distinct⟩
    refine ⟨c,proper,fun i hi j hj h => distinct i hi j hj ?_⟩
    rwa [graph_adj G (List.mem_range.mp hi) (List.mem_range.mp hj)] at h

theorem matrix_correct {K : Type} {values : List K} {n k : Nat}
    {p : Graph → List K → Bool} (h : RAM.Correct values (List.range n) k p) :
    RAM.Correct values (List.range n) k (fun G => p (graph n (matrix n G))) := by
  intro G
  have e := h (graph n (matrix n G))
  rwa [matrix_colorable] at e

end DualColoring.Uniform
