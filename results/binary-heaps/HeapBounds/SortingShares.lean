import HeapBounds.Supply

/-! Proportional selection on the actual integer histograms, using
differences of cumulative floors in any fixed order. -/
namespace HeapBounds.Inventory.Lower.Sorting
open Filter Topology Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false

def portion (p a d : ℕ) := p * a / d

def chunk (p d a n : ℕ) := portion p (a+n) d - portion p a d

theorem chunk_le {p d : ℕ} (h : p ≤ d) (a n : ℕ) : chunk p d a n ≤ n := by
  by_cases hd : d = 0
  · simp [chunk,portion,hd]
  have hp := Nat.pos_of_ne_zero hd
  have e : p*(a+n)/d ≤ p*a/d+n := by
    rw [mul_add,← Nat.add_mul_div_left _ _ hp]
    exact Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
  unfold chunk portion
  omega

variable {α : Type} [LinearOrder α]

def prefixSum (t : Finset α) (a : α → ℕ) (i : α) :=
  ∑ j ∈ t with j < i, a j

theorem telescope (p d : ℕ) (a : α → ℕ) (t : Finset α) :
    ∑ i ∈ t, chunk p d (prefixSum t a i) (a i) = portion p (∑ i ∈ t, a i) d := by
  induction t using Finset.induction_on_max with
  | empty => simp [portion]
  | insert b t hb ih =>
    have nb : b ∉ t := fun h => lt_irrefl b (hb b h)
    have ee (i : α) (hi : i ∈ t) :
        prefixSum (insert b t) a i = prefixSum t a i := by
      simp [prefixSum,filter_insert,(hb i hi).not_gt]
    have zz : prefixSum (insert b t) a b = ∑ i ∈ t, a i := by
      simp [prefixSum,filter_insert,filter_true_of_mem hb]
    rw [sum_insert nb,sum_insert nb,zz,sum_congr rfl (fun i hi =>
        congrArg (fun z => chunk p d z (a i)) (ee i hi)),ih,chunk,add_comm (a b)]
    exact Nat.sub_add_cancel (Nat.div_le_div_right (Nat.mul_le_mul_left p (Nat.le_add_right _ _)))

abbrev Batch (α : Type) := α → Raw

variable [Fintype α]

def total (A : Batch α) : Raw := fun k s => ∑ i, A i k s

def take (p : Raw) (A : Batch α) : Batch α := fun i k s =>
  chunk (p k s) (total A k s) (prefixSum univ (fun j => A j k s) i) (A i k s)

theorem take_le {p : Raw} {A : Batch α} (h : ∀ k s, p k s ≤ total A k s) (i : α) (k : ℕ)
    (s : Sample k) : take p A i k s ≤ A i k s := chunk_le (h k s) _ _

theorem total_take {p : Raw} {A : Batch α} (h : ∀ k s, p k s ≤ total A k s) :
    total (take p A) = p := by
  funext k s
  change (∑ i, chunk _ _ (prefixSum univ (fun j => A j k s) i) (A i k s)) = _
  rw [telescope]
  change portion (p k s) (total A k s) (total A k s) = p k s
  by_cases e : total A k s = 0
  · have a := (h k s).trans_eq e
    simp [portion,e,Nat.eq_zero_of_le_zero a]
  exact Nat.mul_div_cancel _ (Nat.pos_of_ne_zero e)

theorem floor_bound (p a d : ℕ) :
    0 ≤ (p:ℝ)*a/d - portion p a d ∧ (p:ℝ)*a/d - portion p a d ≤ 1 := by
  by_cases he : d = 0
  · simp [portion,he]
  have hp : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he
  rw [sub_nonneg,le_div_iff₀ hp,sub_le_iff_le_add,div_le_iff₀ hp]
  constructor
  · exact_mod_cast Nat.div_mul_le_self (p*a) d
  · have a' := Nat.div_add_mod' (p*a) d
    have b := Nat.mod_lt (p*a) (Nat.pos_of_ne_zero he)
    exact_mod_cast (show p*a ≤ (1 + portion p a d) * d by rw [add_mul,one_mul]; unfold portion; omega)

theorem chunk_bound (p d a n : ℕ) :
    |(chunk p d a n:ℝ) - (p:ℝ)*n/d| ≤ 1 := by
  have h : portion p a d ≤ portion p (a+n) d :=
    Nat.div_le_div_right (Nat.mul_le_mul_left p (Nat.le_add_right _ _))
  have l := floor_bound p a d
  have r := floor_bound p (a+n) d
  rw [Nat.cast_add,mul_add,add_div] at r
  rw [chunk,Nat.cast_sub h,abs_le]
  constructor <;> linarith

theorem norm_le {a b : ℕ} (k : ℕ) (h : a ≤ b) : units k a ≤ units k b := by
  unfold units
  gcongr

theorem norm_one {a : ℕ} {k : ℕ} (h : a ≤ 2^k/32) : units k a ≤ 1 := by
  rw [units,div_le_iff₀ (by positivity),one_mul,mul_comm]
  exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0 < 32)).mp h

omit [LinearOrder α] in
theorem member_bound (A : Batch α) (i : α) (k : ℕ) (s : Sample k) :
    A i k s ≤ total A k s :=
  single_le_sum (f:=fun j => A j k s) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem unit_error (p a d n k : ℕ) (B : ℝ) (h : |(n:ℝ) - (p:ℝ)*a/d| ≤ B) :
    |units k n - units k p * units k a / units k d| ≤ 32*B/(2:ℝ)^k := by
  have eq : units k n - units k p * units k a / units k d =
      32 * ((n:ℝ) - (p:ℝ)*a/d) / 2^k := by
    unfold units
    by_cases hd : d = 0
    · simp [hd]
    field_simp
  rw [eq,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^k),abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 32)]
  gcongr

theorem take_forecast {p : Raw} {A : Batch α} {x m a : ℝ}
    (bound : ∀ k s, p k s ≤ 2^k/32)
    (hp : Forecast (norm p) x) (hm : Forecast (norm (total A)) m) (pos : 0 < m)
    (i : α) (ha : Forecast (norm (A i)) a) :
    Forecast (norm (take p A i)) (x*a/m) := by
  have hn := hp.quota ha hm pos (fun k s => ⟨by unfold norm units; positivity,
    norm_one (bound k s),by unfold norm units; positivity,norm_le k (member_bound A i k s)⟩)
  exact deterministic_round hn (C:=32*1) (fun k _ => unit_error _ _ _ _ k 1 (chunk_bound _ _ _ _))

end
end HeapBounds.Inventory.Lower.Sorting
