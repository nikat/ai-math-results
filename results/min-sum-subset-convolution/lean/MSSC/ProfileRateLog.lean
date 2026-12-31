module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! Binary logarithms of rationals using only integer products and division.

A lower estimate follows from iterated squaring with downward rounding.
Applying it to the reciprocal gives an upper estimate. The proof works
at arbitrary digit count. No logarithm table is trusted. -/

@[expose] public section
namespace MSSC.Edition2.Profile

noncomputable def lg (x : ℝ) : ℝ := Real.log x / Real.log 2

theorem logTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem lg_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : lg x ≤ lg y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx h) logTwo.le

theorem lg_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : lg (x*y) = lg x + lg y := by
  simp only [lg, Real.log_mul hx.ne' hy.ne',add_div]

theorem lg_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : lg (x/y) = lg x - lg y := by
  simp only [lg, Real.log_div hx.ne' hy.ne',sub_div]

theorem lg_pow (k : ℕ) : lg (2^k) = k := by
  unfold lg
  rw [Real.log_pow,mul_div_cancel_right₀ _ logTwo.ne']

theorem lg_two : lg 2 = 1 := by simpa using lg_pow 1

theorem lg_nonneg {x : ℝ} (h : 1 ≤ x) : 0 ≤ lg x :=
  div_nonneg (Real.log_nonneg h) logTwo.le

theorem scaled_floor {a b d : ℕ} (hb : 0 < b) (hd : 0 < d) :
    ((a * d / b : ℕ) : ℝ) / d ≤ (a : ℝ) / b := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast Nat.div_mul_le_self (a*d) b

namespace Binary

def bits (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x =>
    if 2*d*d ≤ x*x then 2^k + bits d k (x*x/(2*d))
    else bits d k (x*x/d)

theorem step {d x b : ℕ} (hd : 0 < d) (hb : 0 < b) (ok : b*d*d ≤ x*x) :
    d ≤ x*x/(b*d) ∧ ((x*x/(b*d) : ℕ) : ℝ) / d ≤
      ((x : ℝ)/d)*((x : ℝ)/d)/b := by
  refine ⟨(Nat.le_div_iff_mul_le (by positivity)).mpr ?_, ?_⟩
  · simpa [Nat.mul_comm, Nat.mul_left_comm,Nat.mul_assoc] using ok
  have e : (↑(x*x/(b*d) : ℕ) : ℝ)*((b:ℝ)*d) ≤ (x:ℝ)*x := by
    exact_mod_cast Nat.div_mul_le_self (x*x) (b*d)
  field_simp
  linarith only [e]

theorem bits_le {d x : ℕ} (hd : 0 < d) (hx : d ≤ x) (k : ℕ) :
    (bits d k x : ℝ) ≤ 2^k * lg ((x:ℝ)/d) := by
  induction k generalizing x with
  | zero =>
    have h : 1 ≤ (x:ℝ)/d := by
      rw [one_le_div (by positivity)]
      exact_mod_cast hx
    simpa [bits] using lg_nonneg h
  | succ k ih =>
    have xp : 0 < (x:ℝ)/d := by
      have : 0 < x := hd.trans_le hx
      positivity
    rw [bits]
    split
    · rename_i h
      obtain ⟨lo,hi⟩ := step hd (by decide : 0 < 2) h
      have hp := hd.trans_le lo
      have le := lg_mono (by positivity) hi
      rw [lg_div (mul_pos xp xp) (by positivity), lg_mul xp xp] at le
      norm_num only [Nat.cast_ofNat,lg_two] at le
      push_cast
      rw [pow_succ]
      linarith only [ih lo, mul_le_mul_of_nonneg_left le (by positivity : (0:ℝ) ≤ 2^k)]
    · obtain ⟨lo,hi⟩ := step hd (by decide : 0 < 1)
        (by simpa using Nat.mul_le_mul hx hx : 1*d*d ≤ x*x)
      rw [one_mul] at lo hi
      rw [Nat.cast_one,div_one] at hi
      have hp := hd.trans_le lo
      have le := lg_mono (by positivity) hi
      rw [lg_mul xp xp] at le
      rw [pow_succ]
      linarith only [ih lo, mul_le_mul_of_nonneg_left le (by positivity : (0:ℝ) ≤ 2^k)]

/-- The numerator and denominator may be unrelated in size. -/
def lower (d k a b : ℕ) : ℤ :=
  let s := b.log2+1
  let m := a*2^s
  let e := (m/b).log2
  ((e:ℤ) - s)*2^k + bits d k (m*d/(b*2^e))

theorem lower_le {d a b : ℕ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    (lower d k a b : ℝ) ≤ 2^k * lg ((a:ℝ)/b) := by
  let s := b.log2+1
  let m := a * 2^s
  let e := (m/b).log2
  have bm : b ≤ m :=
    (show b ≤ 2^s from Nat.lt_log2_self.le).trans (Nat.le_mul_of_pos_left _ ha)
  have h : b * 2^e ≤ m := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hb).mp (Nat.log2_self_le (Nat.div_pos bm hb).ne')
  have p : 0 < b*2^e := by positivity
  have ge : d ≤ m*d/(b*2^e) := (Nat.le_div_iff_mul_le p).mpr (by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right d h)
  have hp := hd.trans_le ge
  have le := lg_mono (by positivity) (scaled_floor (a:=m) p hd)
  have eq : (m:ℝ)/((b*2^e : ℕ):ℝ) = ((a:ℝ)/b)*(2^s/2^e) := by
    unfold m
    push_cast
    field_simp
  rw [eq,lg_mul (by positivity : (0:ℝ) < a/b) (by positivity),
    lg_div (by positivity : (0:ℝ) < 2^s) (by positivity),lg_pow,lg_pow] at le
  change (↑(((e:ℤ)-s)*2^k + bits d k (m*d/(b*2^e))) : ℝ) ≤ _
  push_cast
  linarith only [bits_le hd ge k, mul_le_mul_of_nonneg_left le (by positivity : (0:ℝ) ≤ 2^k)]

def low (a b : ℕ) : ℤ := lower (2^144) 72 a b
def high (a b : ℕ) : ℤ := -low b a
def unit : ℕ := 2^72

theorem low_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (low a b : ℝ) ≤ unit * lg ((a:ℝ)/b) := by
  simpa only [low,unit,Nat.cast_pow,Nat.cast_ofNat] using
    lower_le (by decide : 0 < 2^144) ha hb 72

theorem le_high {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (unit:ℝ) * lg ((a:ℝ)/b) ≤ high a b := by
  have h := low_le hb ha
  rw [lg_div (by positivity) (by positivity)] at h ⊢
  rw [high, Int.cast_neg]
  linarith

end Binary
end MSSC.Edition2.Profile
