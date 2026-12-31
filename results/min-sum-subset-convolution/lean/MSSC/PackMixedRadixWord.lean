import Init

/-! Low-first indexing with an independent radix at each position.
An empty product has a single index. If any radix vanishes, both the
set of indices and the set of digit arrays are empty. -/
namespace MSSC.Edition2.Radix

variable {n : Nat}

def size (u : Fin n → Nat) : Nat := (List.ofFn u).prod
abbrev Digits (u : Fin n → Nat) := ∀ j, Fin (u j)

def stride (u : Fin n → Nat) (k : Nat) := ((List.ofFn u).take k).prod

theorem size_zero (u : Fin 0 → Nat) : size u = 1 := by simp [size]
theorem size_succ (u : Fin (n+1) → Nat) :
    size u = u 0 * size (fun j : Fin n => u j.succ) := by
  simp only [size,List.ofFn_succ,List.prod_cons]

theorem stride_zero (u : Fin n → Nat) : stride u 0 = 1 := by simp [stride]

theorem stride_tail (u : Fin (n+1) → Nat) (j : Nat) :
    stride u (j+1) = u 0 * stride (fun k : Fin n => u k.succ) j := by
  simp only [stride,List.ofFn_succ,List.take_succ_cons,List.prod_cons]

theorem stride_step (u : Fin n → Nat) (j : Fin n) :
    stride u (j.val+1) = stride u j.val * u j := by
  have h : j.val < (List.ofFn u).length := by rw [List.length_ofFn]; exact j.isLt
  rw [stride,stride,List.take_succ_eq_append_getElem h,List.prod_append,List.getElem_ofFn]
  simp

theorem stride_size (u : Fin n → Nat) : stride u n = size u := by
  rw [stride,List.take_of_length_le (by simp)]
  rfl

theorem stride_le {u : Fin n → Nat} {K k : Nat} (cap : ∀ j, u j ≤ K) (le : k ≤ n) :
    stride u k ≤ K^k := by
  induction k with
  | zero => simp [stride_zero]
  | succ k ih =>
    rw [stride_step u ⟨k,le⟩,Nat.pow_succ]
    exact Nat.mul_le_mul (ih (by omega)) (cap _)

theorem size_le {u : Fin n → Nat} {K : Nat} (cap : ∀ j, u j ≤ K) :
    size u ≤ K^n := by rw [← stride_size]; exact stride_le cap (Nat.le_refl _)

theorem positive {u : Fin n → Nat} (h : 0 < size u) (j : Fin n) : 0 < u j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [size_succ] at h
    cases j using Fin.cases with
    | zero => exact Nat.pos_of_mul_pos_right h
    | succ j => exact ih (Nat.pos_of_mul_pos_left h) j

def index : {n : Nat} → {u : Fin n → Nat} → Digits u → Fin (size u)
  | 0, u, _ => ⟨0,by rw [size_zero]; omega⟩
  | n+1, u, x =>
    let tail := index (u:=fun j : Fin n => u j.succ) (fun j => x j.succ)
    ⟨u 0 * tail.val + (x 0).val,by
      rw [size_succ]
      have h := Nat.mul_le_mul_left (u 0) tail.isLt
      rw [Nat.mul_succ] at h
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (x 0).isLt _) h⟩

theorem index_step {u : Fin (n+1) → Nat} (x : Digits u) :
    (index x).val = u 0 * (index (u:=fun j : Fin n => u j.succ) (fun j => x j.succ)).val
      + (x 0).val := by rw [index]

variable {u : Fin n → Nat}

def unindex (z : Fin (size u)) : Digits u := fun j =>
  ⟨z.val / stride u j.val % u j,Nat.mod_lt _ (positive (Nat.zero_lt_of_lt z.isLt) j)⟩

theorem digit (z : Fin (size u)) (j : Fin n) :
    (unindex z j).val = z.val / stride u j.val % u j := rfl

theorem get (x : Digits u) (j : Fin n) :
    (index x).val / stride u j.val % u j = (x j).val := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [index_step]
    cases j using Fin.cases with
    | zero =>
      rw [Fin.val_zero,stride_zero,Nat.div_one,Nat.mul_add_mod,Nat.mod_eq_of_lt (x 0).isLt]
    | succ j =>
      have pos : 0 < u 0 := Nat.zero_lt_of_lt (x 0).isLt
      rw [Fin.val_succ,stride_tail,← Nat.div_div_eq_div_mul,Nat.mul_add_div pos,
        Nat.div_eq_of_lt (x 0).isLt,Nat.add_zero]
      exact ih (u:=fun k => u k.succ) (fun k => x k.succ) j

theorem unindex_index (x : Digits u) : unindex (index x) = x := by
  funext j
  exact Fin.ext (get x j)

theorem index_unindex (z : Fin (size u)) : index (unindex z) = z := by
  induction n with
  | zero =>
    apply Fin.ext
    have a := z.isLt
    have b := (index (unindex z)).isLt
    have := size_zero u
    omega
  | succ n ih =>
    apply Fin.ext
    let v := fun j : Fin n => u j.succ
    have pos := positive (Nat.zero_lt_of_lt z.isLt) (0 : Fin (n+1))
    let tail : Fin (size v) := ⟨z.val / u 0, by
      rw [Nat.div_lt_iff_lt_mul pos,Nat.mul_comm]
      exact Nat.lt_of_lt_of_eq z.isLt (size_succ u)⟩
    have e : (fun j : Fin n => unindex z j.succ) = unindex tail := by
      funext j
      apply Fin.ext
      simp only [digit,Fin.val_succ,stride_tail,tail,v,Nat.div_div_eq_div_mul]
    rw [index_step,e,ih,digit,Fin.val_zero,stride_zero,Nat.div_one,Nat.add_comm]
    exact Nat.mod_add_div ..

end MSSC.Edition2.Radix
