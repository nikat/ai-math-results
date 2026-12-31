import MSSC.PackSortMath

/-! A lower bound counts strictly smaller keys. It identifies the
first matching index even if the list contains repeated records. -/
namespace MSSC.Edition2.Sort

def lower (xs : List Nat) (key : Nat) := xs.countP fun x => decide (x < key)

theorem lower_le_length (xs : List Nat) (key : Nat) : lower xs key ≤ xs.length :=
  List.countP_le_length

theorem lt_lower_iff {xs : List Nat} {key j : Nat} (sorted : xs.Pairwise (· ≤ ·))
    (hj : j < xs.length) : j < lower xs key ↔ xs[j] < key := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    by_cases l : x < key
    · have eq : lower (x::xs) key = lower xs key + 1 :=
        List.countP_cons_of_pos (by simp [l])
      rw [eq]
      cases j with
      | zero => simp [l]
      | succ j => rw [List.getElem_cons_succ,Nat.succ_lt_succ_iff]; exact ih rest _
    · have h : ∀ y ∈ x::xs, ¬y < key := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | h
        · exact l
        · have := first y h
          omega
      have eq : lower (x::xs) key = 0 :=
        List.countP_eq_zero.mpr fun y hy => by simp [h y hy]
      simp [eq,h _ (List.getElem_mem hj)]

theorem lower_mono (xs : List Nat) {key key' : Nat} (le : key ≤ key') :
    lower xs key ≤ lower xs key' := by
  induction xs with
  | nil => simp [lower]
  | cons x xs ih =>
    simp only [lower,List.countP_cons,decide_eq_true_eq] at *
    split <;> split <;> omega

theorem lower_interval (xs : List Nat) (key u : Nat) :
    lower xs ((key+1)*2^u) - lower xs (key*2^u) =
      xs.countP fun x => x/2^u == key := by
  have eq : lower xs ((key+1)*2^u) =
      lower xs (key*2^u) + xs.countP (fun x => x/2^u == key) := by
    induction xs with
    | nil => simp [lower]
    | cons x xs ih =>
      simp only [lower,List.countP_cons,decide_eq_true_eq,beq_iff_eq] at *
      have h := Nat.div_lt_iff_lt_mul (x:=x) (y:=key+1) (Nat.two_pow_pos u)
      have g := Nat.div_lt_iff_lt_mul (x:=x) (y:=key) (Nat.two_pow_pos u)
      split <;> split <;> split <;> omega
  omega

/-- The boundary rounded down to a multiple of the current step. -/
def prefixAt (n d : Nat) := n / 2^d * 2^d

theorem prefix_le (n d : Nat) : prefixAt n d ≤ n :=
  Nat.div_mul_le_self ..

theorem prefix_zero {n d : Nat} (lt : n < 2^d) : prefixAt n d = 0 := by
  simp [prefixAt,Nat.div_eq_of_lt lt]

theorem prefix_step (n d : Nat) :
    prefixAt n d =
      if prefixAt n (d+1) + 2^d ≤ n then prefixAt n (d+1) + 2^d else prefixAt n (d+1) := by
  have p := Nat.two_pow_pos d
  have eq : prefixAt n (d+1) = (n / 2^d / 2 * 2) * 2^d := by
    unfold prefixAt
    rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,Nat.mul_assoc,Nat.mul_comm 2]
  rw [eq,← Nat.succ_mul]
  simp only [← Nat.le_div_iff_mul_le p]
  unfold prefixAt
  split
  · exact congrArg (· * 2^d) (by omega)
  · exact congrArg (· * 2^d) (by omega)

end MSSC.Edition2.Sort
