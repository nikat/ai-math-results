import MSSC.PackMaskBits

/-! Extract and deposit consecutive digits in a selected set of
positions. Input and output use the same least significant bit. -/
namespace MSSC.Edition2.Masks
open MSSC.Edition2.Suffix

def gather (n s x : Nat) := nsum (fun i => 2^(ones i s) * (cell s i * cell x i)) n

def scatter (n s x : Nat) := nsum (fun i => 2^i * (cell s i * cell x (ones i s))) n

theorem gather_step (n s x : Nat) :
    gather (n+1) s x = gather n s x + 2^(ones n s) * (cell s n * cell x n) := rfl

theorem scatter_step (n s x : Nat) :
    scatter (n+1) s x = scatter n s x + 2^n * (cell s n * cell x (ones n s)) := rfl

theorem product_lt (s i x j : Nat) : cell s i * cell x j < 2 := by
  rcases binary s i with h|h <;> rw [h] <;> have := binary x j <;> omega

theorem scatter_lt (n s x : Nat) : scatter n s x < 2^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact last ih (product_lt ..)

theorem gather_lt (n s x : Nat) : gather n s x < 2^(ones n s) := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [gather_step,ones_succ]
    rcases binary s n with h|h
    · simpa only [h,Nat.zero_mul,Nat.mul_zero,Nat.add_zero] using ih
    · rw [h,Nat.one_mul]
      exact last ih (by have := binary x n;omega)

variable {n i s x j : Nat}

theorem scatter_bit (s x : Nat) (lt : i < n) :
    cell (scatter n s x) i = cell s i * cell x (ones i s) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scatter_step]
    by_cases e : i=n
    · subst i
      exact high (scatter_lt ..) (product_lt ..)
    · rw [low _ _ (show i<n by omega)]
      exact ih (by omega)

theorem earlier (lt : i < n) (yes : cell s i = 1) : ones i s < ones n s := by
  have a := ones_mono s lt
  change ones (i+1) s ≤ _ at a
  rw [ones_succ,yes] at a
  exact a

theorem gather_bit (x : Nat) (lt : i < n) (yes : cell s i = 1) :
    cell (gather n s x) (ones i s) = cell x i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [gather_step]
    by_cases e : i=n
    · subst i
      rw [yes,Nat.one_mul]
      exact high (gather_lt ..) (by have := binary x n;omega)
    · rw [low _ _ (earlier (show i<n by omega) yes)]
      exact ih (by omega)

theorem place (lt : j < ones n s) : ∃ i < n, cell s i = 1 ∧ ones i s = j := by
  induction n with
  | zero => change j < 0 at lt;omega
  | succ n ih =>
    rw [ones_succ] at lt
    by_cases h : j < ones n s
    · obtain ⟨i,hi,a,b⟩ := ih h
      exact ⟨i,by omega,a,b⟩
    · have := binary s n
      exact ⟨n,by omega,by omega,by omega⟩

theorem scatter_gather (n s x : Nat) (hx : x < 2^n) :
    scatter n s (gather n s x) = s &&& x := by
  apply ext (scatter_lt ..) (Nat.lt_of_le_of_lt (Nat.and_le_right ..) hx)
  intro i hi
  rw [scatter_bit _ _ hi,and_bit]
  rcases binary s i with no|yes
  · simp [no]
  · rw [gather_bit x hi yes]

theorem gather_scatter (n s x : Nat) (hx : x < 2^(ones n s)) :
    gather n s (scatter n s x) = x := by
  apply ext (gather_lt ..) hx
  intro j hj
  obtain ⟨i,hi,yes,rfl⟩ := place hj
  rw [gather_bit _ hi yes,scatter_bit _ _ hi,yes,Nat.one_mul]

end MSSC.Edition2.Masks
