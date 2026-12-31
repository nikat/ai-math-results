import MSSC.PackInterpolate

/-! Ordinary univariate multiplication as an integral polynomial
certificate. The extra final node is harmless for growing lengths. -/
namespace MSSC.Pack

def weight (n i : Nat) := ((List.range n).map (ord i)).sum

theorem weight_bound (n i : Nat) : weight n i ≤ n*n := by
  have h : ∀ xs : List Nat, (∀ j ∈ xs, j < n) → (xs.map (ord i)).sum ≤ n * xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons a xs ih =>
      intro ha
      have le : ord i a ≤ n := by have := ha a (by simp); unfold ord; split <;> omega
      have sub := ih (fun j hj => ha j (List.mem_cons_of_mem _ hj))
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
      omega
  simpa [weight] using h (List.range n) (by simp)

def dual (n i j : Nat) (q : Int) :=
  lag i (List.range n) j q * q^(n*n-weight n i)

theorem dual_degree (n i j : Nat) : Degree (2*(n*n)) (dual n i j) := by
  have h := lag_degree (n:=n) (List.range n) i j (fun k hk => Nat.le_of_lt (List.mem_range.mp hk))
  rw [List.length_range] at h
  exact (h.shift (n*n-weight n i)).mono (by omega)

theorem dual_apply (n i m : Nat) (h : m < n) :
    Leading (n*n) (if m = i then 1 else 0) (fun q =>
      accum (List.range (n+1)) (fun j => q^(j*m) * dual n i j q)) := by
  let r := List.range n
  have low : Leading (weight n i) (if m = i then 1 else 0)
      (fun q => times r (fun j => sep i j q (q^m))) := by
    by_cases e : m = i
    · subst m
      rw [ite_eq_left rfl]
      exact Leading.times r (ord i) (fun j q => sep i j q (q^i)) (fun j _ => sep_lead i j)
    · intro q _
      refine ⟨0, ?_⟩
      dsimp only
      rw [times_zero r _ m (List.mem_range.mpr h) (by simp [sep,Ne.symm e])]
      simp [e]
  have top := low.mul (Leading.mono (n*n-weight n i) 1)
  rw [Nat.add_sub_of_le (weight_bound n i), Int.mul_one] at top
  intro q hq
  obtain ⟨u,hu⟩ := top q hq
  refine ⟨u, Eq.trans ?_ hu⟩
  dsimp only
  rw [← lag_eval, Int.one_mul]
  unfold curve eval r
  rw [List.length_range, ← accum_mul]
  apply accum_congr
  intro j _
  simp only [dual,id_eq]
  rw [Nat.mul_comm j m, Int.pow_mul]
  ac_rfl

theorem map_finRange (n : Nat) :
    (List.finRange n).map Fin.val = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons,List.map_map,List.range_succ_eq_map,← ih,List.map_map]
    rfl

/-- The output is zero-padded by one coefficient when both inputs are nonempty. -/
def mulForm (a b : Nat) (x : Fin a) (y : Fin b) (z : Fin (a+b)) : Int :=
  if x.val+y.val=z.val then 1 else 0

def mulPlan (a b : Nat) : Formula (mulForm a b) where
  Idx := Fin (a+b+1)
  rows := List.finRange (a+b+1)
  degree := 2*((a+b)*(a+b))
  order := (a+b)*(a+b)
  left := fun j x q => q^(j.val*x.val)
  right := fun j y q => q^(j.val*y.val)
  out := fun j z => dual (a+b) z.val j.val
  dl := by
    intro j x
    have le := Nat.mul_le_mul (show j.val ≤ a+b by omega) (show x.val ≤ a+b by omega)
    simpa using monomial _ 1 (Nat.le_trans le (by omega : (a+b)*(a+b) ≤ 2*((a+b)*(a+b))))
  dr := by
    intro j y
    have le := Nat.mul_le_mul (show j.val ≤ a+b by omega) (show y.val ≤ a+b by omega)
    simpa using monomial _ 1 (Nat.le_trans le (by omega : (a+b)*(a+b) ≤ 2*((a+b)*(a+b))))
  dz := fun j z => dual_degree _ _ _
  exact := by
    intro x y z q hq
    obtain ⟨e,he⟩ := dual_apply (a+b) z.val (x.val+y.val) (by omega) q hq
    refine ⟨e, Eq.trans ?_ he⟩
    dsimp only
    rw [← map_finRange, accum_map]
    simp only [Nat.mul_add,Int.pow_add]

theorem mulPlan_size (a b : Nat) : (mulPlan a b).rows.length = a+b+1 :=
  List.length_finRange

theorem integer_mul_powers (a b n : Nat) :
    ∃ A : List (Tensor.Term (Fin a) (Fin b) (Fin (a+b)) n),
      Tensor.Represents (mulForm a b) A ∧
      A.length = (a+b+1)^n * (2*((a+b)*(a+b))*n+1)^3 := by
  have h := (mulPlan a b).integral_powers n
  rw [mulPlan_size] at h
  exact h

end MSSC.Pack
