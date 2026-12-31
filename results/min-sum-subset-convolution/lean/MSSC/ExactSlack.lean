import MSSC.CyclicResidue
import MSSC.CyclicRates
import MSSC.ExactPrefix

/-! Combine the exact size of the candidate interval with the digit
convolution bound. The report cap and the modulus are controlled at
each position, including trials that do not win. -/
namespace MSSC.ExactFilter

variable {n β J K B A i q a : Nat} {ps : List Joint.Pool} {rs : List Nat}

def rate (J K i : Nat) := min K.log2 (bitWidth J K * i)

theorem rate_le (hk : K ≤ 2^n) : rate J K i ≤ n := by
  by_cases h : K = 0
  · simp [rate,h]
  have lt : K < 2^(n+1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos n; omega
  exact Nat.le_trans (Nat.min_le_left ..) (Nat.le_of_lt_succ ((Nat.log2_lt h).mpr lt))

theorem interval_size (hj : 0 < J) (hk : K ≤ 2^n) (hb : B ≤ n+β+10) :
    limit (B*2^bitWidth J K) ≤ (n+β+2)^24 * 2^(n/J) := by
  have log : K.log2 ≤ n := by
    by_cases z : K = 0
    · simp [z]
    have pos := Nat.two_pow_pos n
    exact Nat.le_of_lt_succ ((Nat.log2_lt z).mpr (by rw [Nat.pow_succ]; omega))
  have w : bitWidth J K ≤ 4+n/J := by
    unfold bitWidth
    have hi := Nat.div_le_div_right (c:=J) (show K.log2+1 ≤ n+J by omega)
    rw [Nat.add_div_right _ hj] at hi
    omega
  refine Nat.le_trans (trial_bound hk hb) (Nat.le_trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) w)) ?_)
  rw [Nat.pow_add 2 4,←Nat.mul_assoc,Nat.pow_add _ 20 4]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

def trialDegree (J a : Nat) := 24 + (4*(24*J+1)+2*a+30)

/-- A uniform bound for all trials of a stage. Charge one cyclic
product per candidate, even if the trial aborts before computing it. -/
theorem product_trials (h : Caps A B (2^bitWidth J K) 1 1 ps rs) (len : ps.length = J)
    (hk : K ≤ 2^n) (hb : B ≤ n+β+10) (hi : i < J) (ha : 0 < a)
    (hq : 0 < q ∧ q ≤ limit (B*2^bitWidth J K)) :
    let Q := (rs.take i).prod * q
    ∃ pos : 0 < Q, ∀ f g : Fin Q → Int,
      limit (B*2^bitWidth J K) * (Cyclic.solve a pos f g).2 ≤
        (n+β+2)^trialDegree J a * 2^(rate J K (i+1)+n/a+n/J) := by
  obtain ⟨pos,bound⟩ := trial_size h len hk hb hi hq
  refine ⟨pos,?_⟩
  intro f g
  have t := Cyclic.solve_rate pos ha (rate_le (J:=J) (i:=i+1) hk) bound f g
  refine Nat.le_trans (Nat.mul_le_mul (interval_size (by omega : 0 < J) hk hb) t) ?_
  rw [trialDegree,Nat.pow_add _ 24,Nat.pow_add 2 _ (n/J)]
  rw [Nat.mul_comm (2^(rate J K (i+1)+n/a)) (2^(n/J))]
  exact Nat.le_of_eq (Nat.mul_mul_mul_comm ..)

/-- Nine factors each of trial and interpolation overhead
fit below the original rounded time exponent. -/
theorem time_slack (n : Nat) (hj : 100000000 ≤ J) (ha : 100000000 ≤ a) :
    1484513816*n/1000000000 + 9*(n/a+n/J) ≤ 1484514*n/1000000 := by
  have := Nat.div_le_div_left (a:=n) hj (by decide)
  have := Nat.div_le_div_left (a:=n) ha (by decide)
  omega

theorem space_slack (n : Nat) (hj : 100000000 ≤ J) (ha : 100000000 ≤ a) :
    1371616630*n/1000000000 + 9*(n/a+n/J) ≤ 1371800*n/1000000 := by
  have := Nat.div_le_div_left (a:=n) hj (by decide)
  have := Nat.div_le_div_left (a:=n) ha (by decide)
  omega

end MSSC.ExactFilter
