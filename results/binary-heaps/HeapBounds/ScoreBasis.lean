import HeapBounds.ScoreKernel

/-!
# Coefficients of finite score observations

Each score observation is a monomial or zero. The exponents are
uniformly bounded, so coefficient extraction commutes with the
expectation functional by finite summation.
-/
namespace HeapBounds.Truncation.Concrete.Boundary.Series
open Inventory.Lower.ThirtyOne Finset
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

theorem basis7 (q : ℝ) (x : seven.S) : s7 q x = s7 1 x * q^score7 x := by
  cases x <;> simp [s7]

theorem bound7 (z : seven.S) : score7 z ≤ 10 := by
  have t (x : triple.S) : tripleScore x ≤ 2 := by cases x <;> simp [tripleScore]
  rcases z with w | (⟨l,r⟩|⟨p,r⟩)
  · exact le_rfl
  · change tripleScore l + tripleScore r ≤ 10
    have h := t l
    have h' := t r
    omega
  · change 1 + tripleScore r ≤ 10
    have := t r
    omega

theorem small7 (x : seven.S) (h : score7 x < 10) : s7 1 x = 1 := by
  cases x
  · exact False.elim (Nat.lt_irrefl 10 h)
  · simp [s7]

theorem basis15 (q : ℝ) (x : fifteen.S) : s15 q x = s15 1 x * q^score15 x := by
  rcases x with w | (⟨l,r⟩|⟨p,r⟩)
  · simp [s15]
  · change s7 q l * s7 q r = s7 1 l * s7 1 r * q^(score7 l + score7 r)
    rw [basis7 q l,basis7 q r,pow_add]
    ring
  · simp [s15]

theorem bound15 (x : fifteen.S) : score15 x ≤ 20 := by
  rcases x with w | (⟨l,r⟩|⟨p,r⟩)
  · exact (by decide : 10 ≤ 20)
  · exact add_le_add (bound7 l) (bound7 r)
  · exact (by decide : 10 ≤ 20)

theorem small15 (x : fifteen.S) (h : score15 x < 10) : s15 1 x = 1 := by
  rcases x with w | (⟨l,r⟩|⟨p,r⟩)
  · exact False.elim (Nat.lt_irrefl 10 h)
  · change score7 l + score7 r < 10 at h
    change s7 1 l * s7 1 r = 1
    rw [small7 l (by omega),small7 r (by omega),one_mul]
  · exact False.elim (Nat.lt_irrefl 10 h)

theorem basis31 (q : ℝ) (x : thirtyOne.S) : s31 q x = s31 1 x * q^score31 x := by
  rcases x with w | (⟨l,r⟩|⟨p,r⟩)
  · simp [s31]
  · change s15 q l * s15 q r = s15 1 l * s15 1 r * q^(score15 l + score15 r)
    rw [basis15 q l,basis15 q r,pow_add]
    ring
  · simp [s31]

theorem bound31 (x : thirtyOne.S) : score31 x ≤ 40 := by
  rcases x with w | (⟨l,r⟩|⟨p,r⟩)
  · exact (by decide : 10 ≤ 40)
  · exact add_le_add (bound15 l) (bound15 r)
  · exact (by decide : 10 ≤ 40)

theorem small31 (x : thirtyOne.S) (h : score31 x < 10) : s31 1 x = 1 := by
  rcases x with w | (⟨l,r⟩|⟨p,r⟩)
  · exact False.elim (Nat.lt_irrefl 10 h)
  · change score15 l + score15 r < 10 at h
    change s15 1 l * s15 1 r = 1
    rw [small15 l (by omega),small15 r (by omega),one_mul]
  · exact False.elim (Nat.lt_irrefl 10 h)

theorem basis63 (q : ℝ) (x : layer5.S) : s63 q x = s63 1 x * q^score63 x := by
  rcases x with w | (⟨l,r⟩|⟨p,r⟩)
  · simp [s63]
  · change s31 q l * s31 q r = s31 1 l * s31 1 r * q^(score31 l + score31 r)
    rw [basis31 q l,basis31 q r,pow_add]
    ring
  · simp [s63]

theorem bound63 (x : layer5.S) : score63 x ≤ 80 := by
  rcases x with w | (⟨l,r⟩|⟨p,r⟩)
  · exact (by decide : 10 ≤ 80)
  · exact add_le_add (bound31 l) (bound31 r)
  · exact (by decide : 10 ≤ 80)

theorem small63 (x : layer5.S) (h : score63 x < 10) : s63 1 x = 1 := by
  rcases x with w | (⟨l,r⟩|⟨p,r⟩)
  · exact False.elim (Nat.lt_irrefl 10 h)
  · change score31 l + score31 r < 10 at h
    change s31 1 l * s31 1 r = 1
    rw [small31 l (by omega),small31 r (by omega),one_mul]
  · exact False.elim (Nat.lt_irrefl 10 h)

theorem safe (x : layer5.S) (h : score63 x < 10) : unreserved x = true := by
  have n (y : thirtyOne.S) (hy : score31 y < 10) : right31 y = false := by
    cases y
    · exact False.elim (Nat.lt_irrefl 10 hy)
    · rfl
  rcases x with w | (⟨l,r⟩|⟨p,r⟩)
  · exact False.elim (Nat.lt_irrefl 10 h)
  · change score31 l + score31 r < 10 at h
    change (!(right31 l || right31 r)) = true
    rw [n l (by omega),n r (by omega)]
    rfl
  · exact False.elim (Nat.lt_irrefl 10 h)

def coeff (i : ℕ) (x : layer5.S) := if i = score63 x then s63 1 x else 0

theorem finite (q : ℝ) (x : layer5.S) :
    s63 q x = ∑ i ∈ range 81, coeff i x * q^i := by
  rw [basis63]
  have h : score63 x < 81 := Nat.lt_succ_of_le (bound63 x)
  simp [coeff,ite_mul,h]

theorem eval_sum (d : Dist layer5.S) (q : ℝ) (n : ℕ) :
    d.eval (fun x => ∑ i ∈ range n, coeff i x * q^i) =
      ∑ i ∈ range n, d.eval (coeff i) * q^i := by
  induction n with
  | zero => simp [Dist.const]
  | succ n ih => simp only [sum_range_succ,Dist.add,Dist.scale_right,ih]

theorem extract_sum (d : Dist layer5.S) (j n : ℕ) :
    Score.extract j (fun q => ∑ i ∈ range n, d.eval (coeff i) * q^i) =
      ∑ i ∈ range n, d.eval (coeff i) * (if j = i then 1 else 0) := by
  induction n with
  | zero => simp [Score.ex_const]
  | succ n ih => simp only [sum_range_succ,Score.ex_add,Score.ex_mul,Score.extract_pow,ih]

theorem extract_eval (d : Dist layer5.S) (j : ℕ) (h : j < 81) :
    Score.extract j (fun q => d.eval (s63 q)) = d.eval (coeff j) := by
  have e (q : ℝ) : d.eval (s63 q) = ∑ i ∈ range 81, d.eval (coeff i) * q^i := by
    rw [funext (finite q),eval_sum]
  rw [funext e,extract_sum]
  simp [h]

theorem x_coeff (x : layer5.S) : Dist.indicator scoreX x = ∑ k ∈ range 9, coeff k x := by
  by_cases h : score63 x < 9
  · have he : score63 x < 10 := by omega
    simp [Dist.indicator,scoreX,coeff,small63 x he,safe x he,h,show score63 x ≤ 8 by omega]
  · have e : ¬score63 x ≤ 8 := by omega
    simp [Dist.indicator,scoreX,coeff,e,h]

theorem z_coeff (x : layer5.S) : Dist.indicator scoreZ x = coeff 9 x := by
  by_cases h : score63 x = 9
  · have he : score63 x < 10 := by omega
    simp [Dist.indicator,scoreZ,coeff,small63 x he,safe x he,h]
  · simp [Dist.indicator,scoreZ,coeff,h,Ne.symm h]

theorem x_sum (d : Dist layer5.S) : d.probability scoreX =
    ∑ k ∈ range 9, Score.extract k (fun q => d.eval (s63 q)) := by
  have e (k : ℕ) (hk : k ∈ range 9) :
      Score.extract k (fun q => d.eval (s63 q)) = d.eval (coeff k) :=
    extract_eval d k (by have := mem_range.mp hk; omega)
  rw [sum_congr rfl e]
  have h := eval_sum d 1 9
  simp only [one_pow,mul_one] at h
  rw [← h,← funext x_coeff]
  rfl

theorem z_sum (d : Dist layer5.S) :
    d.probability scoreZ = Score.extract 9 (fun q => d.eval (s63 q)) := by
  rw [extract_eval d 9 (by decide),← funext z_coeff]
  rfl

end
end HeapBounds.Truncation.Concrete.Boundary.Series

