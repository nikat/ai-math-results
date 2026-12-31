import HeapBounds.Common

/-!
# The digital term in the second-order note

This supplement proves the sharp bounds for the sum in (3) for all
integers and both extremal families. The identification of this sum
with the second term of the comparison count is a paper argument.
-/
namespace HeapBounds.ShapeCost
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option Elab.async false

def g (x : ℝ) : ℝ := (1+x^2)/(1+x)

def digit (x : ℝ) : ℝ := if x < 1/2 then 0 else 1

def shift (x : ℝ) : ℝ := 2*x-digit x

def h (x : ℝ) : ℝ :=
  if x < 1/2 then
    if x < 1/3 then 1/60+(x-1/3)/6 else 1/60-(x-1/3)/6
  else
    if x < 2/3 then (x-2/3)/24 else -(x-2/3)/6

theorem tangent {x : ℝ} (a : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) :
    g a + (x-a)*(1-2/(1+a)^2) ≤ g x := by
  have e : g x - (g a + (x-a)*(1-2/(1+a)^2)) =
      2*(x-a)^2/((1+x)*(1+a)^2) := by
    unfold g
    field_simp
    ring
  apply sub_nonneg.mp
  rw [e]
  positivity

/-! The number of transitions in the low k bits followed by a zero. -/

def signal (x : ℝ) : ℝ := if digit x = digit (shift x) then 0 else 1

def lowerCharge (x : ℝ) : ℝ :=
  if x = 0 then 0 else if x < 1/3 then 1/60
  else if x < 1/2 then 1/60+(x-1/3)/4
  else if x < 2/3 then (2/3-x)/10 else (x-2/3)/8

def upperCharge (x : ℝ) : ℝ :=
  if x < 1/2 then x-x^2/2 else (1-x)/2+1/16

theorem charge_pos {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    0 ≤ lowerCharge x ∧ 0 ≤ upperCharge x := by
  constructor
  · unfold lowerCharge
    split_ifs <;> linarith
  · unfold upperCharge
    split <;> nlinarith

theorem signal_cases {x : ℝ} :
    signal x = if x < 1/4 then 0 else if x < 3/4 then 1 else 0 := by
  unfold signal shift digit
  split_ifs <;> norm_num at * <;> linarith

theorem repeat_step {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    17/20 + (1-signal x)/315 + h (shift x) - h x ≤ g x := by
  rw [signal_cases]
  by_cases hl : x < 1/2
  · by_cases hj : x < 1/4
    · apply le_trans _ (tangent (1/6) hx (by norm_num))
      norm_num [g,h,shift,digit,hl,hj,show 2*x < 1/2 by linarith,
        show x < 1/3 by linarith]
      split <;> linarith
    · apply le_trans _ (tangent (1/3) hx (by norm_num))
      norm_num [g,h,shift,digit,hl,hj,show x < 3/4 by linarith,
        show ¬2*x < 1/2 by linarith]
      split_ifs <;> linarith
  · by_cases hj : x < 3/4
    · apply le_trans _ (tangent (2/3) hx (by norm_num))
      norm_num [g,h,shift,digit,hl,hj,show ¬x < 1/4 by linarith,
        show 2*x-1 < 1/2 by linarith]
      split_ifs <;> linarith
    · apply le_trans _ (tangent (3/4) hx (by norm_num))
      norm_num [g,h,shift,digit,hl,hj,show ¬x < 1/4 by linarith,
        show ¬2*x-1 < 1/2 by linarith,show ¬x < 2/3 by linarith]
      split <;> linarith

theorem pointwise {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    17/20 + h (shift x) - h x ≤ g x := by
  have h := repeat_step hx hu
  unfold signal at h
  split at h <;> linarith

theorem shift_unit {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    0 ≤ shift x ∧ shift x < 1 := by
  unfold shift digit
  split <;> constructor <;> linarith

def orbitPoint : ℕ → ℝ → ℝ
  | 0, x => x
  | k+1, x => orbitPoint k (shift x)

def orbit : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k+1, x => g x + orbit k (shift x)

theorem orbit_bounds (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    17/20*k - h x + h (orbitPoint k x) ≤ orbit k x ∧ orbit k x ≤ k := by
  induction k generalizing x with
  | zero => simp [orbit, orbitPoint]
  | succ k ih =>
    have hq := shift_unit hx hu
    have hi := ih hq.1 hq.2
    have hg : g x ≤ 1 := by
      rw [g, div_le_iff₀ (by linarith : 0 < 1+x)]
      nlinarith
    rw [orbit, orbitPoint, Nat.cast_succ]
    constructor <;> linarith only [hi.1, hi.2, hg, pointwise hx hu]


/-- Fractional part of m/2^j. In the application m = n+1. -/
def residue (m j : ℕ) : ℝ := (m % (2^j) : ℕ) / (2^j : ℝ)

def correction (m k : ℕ) : ℝ := ∑ j ∈ range k, g (residue m (j+1))

theorem unit (m j : ℕ) : 0 ≤ residue m j ∧ residue m j < 1 := by
  rw [residue]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ (by positivity : 0 < (2:ℝ)^j), one_mul]
  have hn := Nat.mod_lt m (show 0 < 2^j by positivity)
  exact_mod_cast hn

theorem halve (m j : ℕ) : shift (residue m (j+1)) = residue m j := by
  have r : m % (2^(j+1)) % (2^j) = m % (2^j) := by
    rw [pow_succ, Nat.mod_mul_right_mod]
  have h : m % (2^(j+1)) < 2^j*2 := by
    rw [← pow_succ]
    exact Nat.mod_lt _ (by positivity)
  have p : 0 < (2:ℝ)^j := by positivity
  unfold shift digit residue
  rw [show (2:ℝ)^(j+1) = 2^j*2 by rw [pow_succ]]
  by_cases hl : m % (2^(j+1)) < 2^j
  · have hl' : ((m % 2^(j+1) : ℕ) : ℝ) < 2^j := by exact_mod_cast hl
    rw [Nat.mod_eq_of_lt hl] at r
    rw [ite_eq_left ((div_lt_iff₀ (by positivity)).mpr (by linarith)), ← r]
    field_simp
    ring
  · have hl' : (2:ℝ)^j ≤ ((m % 2^(j+1) : ℕ) : ℝ) := by
      exact_mod_cast (le_of_not_gt hl)
    rw [Nat.mod_eq_sub_mod (le_of_not_gt hl), Nat.mod_eq_of_lt (by omega)] at r
    rw [ite_eq_right (not_lt_of_ge ((le_div_iff₀ (by positivity)).mpr (by linarith))),
      ← r, Nat.cast_sub (le_of_not_gt hl)]
    push_cast
    field_simp

theorem identify (m k : ℕ) :
    orbitPoint k (residue m k) = 0 ∧ orbit k (residue m k) = correction m k := by
  induction k with
  | zero => simp [orbitPoint, residue, orbit, correction, Nat.mod_one]
  | succ k ih =>
    rw [orbitPoint, orbit, halve, ih.1, ih.2]
    simp [correction, sum_range_succ, add_comm]

theorem bounds (m k : ℕ) :
    17/20*k - 1/18 ≤ correction m k ∧ correction m k ≤ k := by
  have hq := orbit_bounds k (unit m k).1 (unit m k).2
  rw [(identify m k).1, (identify m k).2] at hq
  have ha : h 0 = -7/180 := by norm_num [h]
  have hb : h (residue m k) ≤ 1/60 := by
    unfold h
    split_ifs <;> linarith
  exact ⟨by linarith only [ha,hb,hq.1], hq.2⟩

theorem perfect (k : ℕ) : correction (2^k) k = k := by
  have e : residue (2^k) k = 0 := by simp [residue]
  rw [← (identify (2^k) k).2, e]
  clear e
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    rw [orbit, show shift 0 = 0 by norm_num [shift, digit], ih]
    norm_num [g, add_comm]

theorem cycle (k : ℕ) :
    orbit k (1/3) ≤ 17/20*k ∧ orbit k (2/3) ≤ 17/20*k + 1/60 := by
  induction k with
  | zero => norm_num [orbit]
  | succ k ih =>
    rw [orbit, orbit, show shift (1/3) = 2/3 by norm_num [shift, digit],
      show shift (2/3) = 1/3 by norm_num [shift, digit], Nat.cast_succ,
      show g (1/3) = 5/6 by norm_num [g], show g (2/3) = 13/15 by norm_num [g]]
    constructor <;> linarith only [ih.1, ih.2]

theorem lip {y t : ℝ} (ht : 0 ≤ t) (hy : t ≤ y) : g (y-t) ≤ g y + t := by
  have hx : 0 ≤ y-t := by linarith
  have h : 0 ≤ y := by linarith
  have hh : 0 ≤ (1+y)*(1+(y-t))-1 := by nlinarith [mul_nonneg h hx]
  have e : g y+t - g (y-t) =
      2*t*((1+y)*(1+(y-t))-1)/((1+y)*(1+(y-t))) := by
    unfold g
    field_simp
    ring
  apply sub_nonneg.mp
  rw [e]
  positivity

theorem truncate (k : ℕ) {y t : ℝ} (hy : y = 1/3 ∨ y = 2/3) (ht : 0 ≤ t)
    (hr : 2^k*t ≤ 2/3) :
    orbit k (y-t) ≤ orbit k y + (2^k-1)*t := by
  induction k generalizing y t with
  | zero => norm_num [orbit]
  | succ k ih =>
    have h1 : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
    rw [pow_succ] at hr
    have h2 : t ≤ 1/3 := by nlinarith [mul_le_mul_of_nonneg_right h1 ht]
    have hg := lip ht (show t ≤ y by rcases hy with rfl|rfl <;> linarith)
    rw [orbit, orbit]
    cases k with
    | zero =>
      simp only [orbit, Nat.zero_add, pow_one]
      linarith only [hg]
    | succ k =>
      have h3 : 2 ≤ (2:ℝ)^(k+1) := by
        rw [pow_succ]
        linarith only [show 1 ≤ (2:ℝ)^k from one_le_pow₀ (by norm_num)]
      have h4 : t ≤ 1/6 := by nlinarith [mul_le_mul_of_nonneg_right h3 ht]
      have e : shift (y-t) = shift y - 2*t := by
        rcases hy with rfl|rfl <;> unfold shift digit <;> split_ifs <;> linarith
      have cycle' : shift y = 1/3 ∨ shift y = 2/3 := by
        rcases hy with rfl|rfl <;> norm_num [shift, digit]
      have estimate := ih cycle' (show 0 ≤ 2*t by positivity)
        (by linarith only [hr])
      rw [e, pow_succ _ (k+1)]
      linarith only [hg, estimate]

def alt (k : ℕ) := 2^k + 2^k/3

theorem alternating (k : ℕ) :
    2^k ≤ alt k ∧ alt k < 2^(k+1) ∧ correction (alt k) k ≤ 17/20*k + 2/3 := by
  have pos : 0 < (2:ℕ)^k := by positivity
  have hm : 2^k/3 < (2:ℕ)^k := by omega
  unfold alt
  rw [pow_succ]
  refine ⟨by omega, by omega, ?_⟩
  let t := ((2^k % 3 : ℕ) : ℝ)/(3*(2:ℝ)^k)
  have ht : 0 ≤ t := by unfold t; positivity
  have hr : 2^k*t ≤ 2/3 := by
    have hn : ((2^k % 3 : ℕ) : ℝ) ≤ 2 := by
      exact_mod_cast (show 2^k % 3 ≤ 2 by omega)
    unfold t
    field_simp
    linarith
  have hq : residue (2^k + 2^k/3) k = 1/3-t := by
    have hmod : (2^k + 2^k/3) % 2^k = 2^k/3 := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.add_sub_cancel_left, Nat.mod_eq_of_lt hm]
    have hcast : ((2^k % 3 : ℕ) : ℝ)+3*((2^k/3 : ℕ) : ℝ) = (2:ℝ)^k := by
      exact_mod_cast Nat.mod_add_div (2^k) 3
    rw [residue, hmod]
    unfold t
    field_simp
    linarith only [hcast]
  rw [← (identify _ k).2, hq]
  have e := truncate k (Or.inl rfl : (1:ℝ)/3 = 1/3 ∨ (1:ℝ)/3 = 2/3) ht hr
  linarith only [e, hr, ht, (cycle k).1]

theorem chord {x a b : ℝ} (ha : 0 ≤ a) (hl : a ≤ x) (hr : x ≤ b) :
    g x ≤ g a + (x-a)*(1-2/((1+a)*(1+b))) := by
  have hx := ha.trans hl
  have hb := hx.trans hr
  have e : g a + (x-a)*(1-2/((1+a)*(1+b))) - g x =
      2*(x-a)*(b-x)/((1+x)*(1+a)*(1+b)) := by
    unfold g
    field_simp
    ring
  apply sub_nonneg.mp
  rw [e]
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hl))
    (sub_nonneg.mpr hr)) (by positivity)

theorem cost_change {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    g x + lowerCharge x - lowerCharge (shift x) ≤ 1-3*signal x/20 := by
  unfold g
  rw [signal_cases]
  by_cases h₁ : x < 1/4
  · have h := chord le_rfl hx hu.le
    norm_num [g] at h
    rw [shift,digit,ite_eq_left (show x < 1/2 by linarith),sub_zero]
    simp only [lowerCharge,h₁,ite_true,show x < 1/3 by linarith,
      show 2*x < 1/2 by linarith,show 2*x = 0 ↔ x = 0 by constructor <;> intro <;> linarith]
    split_ifs <;> linarith
  by_cases h₂ : x < 1/2
  · rw [shift,digit,ite_eq_left h₂,sub_zero]
    simp only [lowerCharge,h₁,h₂,ite_true,ite_false,show x ≠ 0 by linarith,
      show 2*x ≠ 0 by linarith,show ¬2*x < 1/3 by linarith,
      show ¬2*x < 1/2 by linarith,show x < 3/4 by linarith]
    by_cases h₃ : x < 1/3
    · have h := chord (by norm_num : (0:ℝ) ≤ 1/4) (le_of_not_gt h₁) h₃.le
      norm_num [g] at h
      rw [ite_eq_left h₃,ite_eq_left (show 2*x < 2/3 by linarith)]
      linarith
    · have h := chord (by norm_num : (0:ℝ) ≤ 1/3) (le_of_not_gt h₃) h₂.le
      norm_num [g] at h
      rw [ite_eq_right h₃,ite_eq_right (show ¬2*x < 2/3 by linarith)]
      linarith
  rw [shift,digit,ite_eq_right h₂]
  simp only [lowerCharge,h₁,h₂,ite_false,show x ≠ 0 by linarith,
    show ¬x < 1/3 by linarith]
  by_cases h₃ : x < 3/4
  · rw [ite_eq_left h₃,ite_eq_left (show 2*x-1 < 1/2 by linarith)]
    by_cases h₄ : x < 2/3
    · have h := chord (by norm_num : (0:ℝ) ≤ 1/2) (le_of_not_gt h₂) h₄.le
      norm_num [g] at h
      rw [ite_eq_left h₄,ite_eq_left (show 2*x-1 < 1/3 by linarith)]
      split <;> linarith
    · have h := chord (by norm_num : (0:ℝ) ≤ 2/3) (le_of_not_gt h₄) h₃.le
      norm_num [g] at h
      rw [ite_eq_right h₄,ite_eq_right (show 2*x-1 ≠ 0 by linarith),
        ite_eq_right (show ¬2*x-1 < 1/3 by linarith)]
      linarith
  · have h := chord (by norm_num : (0:ℝ) ≤ 3/4) (le_of_not_gt h₃) hu.le
    norm_num [g] at h
    rw [ite_eq_right h₃,ite_eq_right (show ¬x < 2/3 by linarith),
      ite_eq_right (show 2*x-1 ≠ 0 by linarith),ite_eq_right (show ¬2*x-1 < 1/3 by linarith),
      ite_eq_right (show ¬2*x-1 < 1/2 by linarith)]
    split <;> linarith

theorem cost_runs {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    1-g x ≤ upperCharge (shift x)-upperCharge x+signal x/2 := by
  have h : 1-g x ≤ 3/16 := by
    rw [sub_le_comm,g,le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (32*x-13)]
  rw [signal_cases,shift,digit]
  by_cases hl : x < 1/2
  · rw [ite_eq_left hl,sub_zero]
    by_cases hj : x < 1/4
    · have e : upperCharge (2*x)-upperCharge x - (1-g x) =
          x^2*(1-3*x)/(2*(1+x)) := by
        simp only [upperCharge,hl,ite_true,show 2*x < 1/2 by linarith,g]
        field_simp
        ring
      have r : 0 ≤ x^2*(1-3*x)/(2*(1+x)) :=
        div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)
      rw [ite_eq_left hj]
      linarith only [e,r]
    · simp only [upperCharge,hl,hj,ite_true,ite_false,show x < 3/4 by linarith,
        show ¬2*x < 1/2 by linarith]
      nlinarith [mul_nonneg (show 0 ≤ 1/2-x by linarith) (show 0 ≤ 3/2-x by linarith)]
  · rw [ite_eq_right hl,ite_eq_right (show ¬x < 1/4 by linarith)]
    by_cases hj : x < 3/4
    · have b := (charge_pos (show 0 ≤ 2*x-1 by linarith)
        (show 2*x-1 < 1 by linarith)).2
      rw [ite_eq_left hj,show upperCharge x=(1-x)/2+1/16 by rw [upperCharge,ite_eq_right hl]]
      linarith
    · simp only [upperCharge,hl,hj,ite_false,show ¬2*x-1 < 1/2 by linarith]
      rw [sub_le_comm,g,le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (1-x)]

def bit (m : ℕ) : ℕ → Bool
  | 0 => false
  | j+1 => m.testBit j

def transitions (m k : ℕ) : ℕ :=
  ∑ j ∈ range k, if bit m (j+1) = bit m j then 0 else 1

theorem digit_bit (m j : ℕ) :
    digit (residue m j) = if bit m j then 1 else 0 := by
  cases j with
  | zero => norm_num [bit,residue,digit,Nat.mod_one]
  | succ j =>
    have a : m / 2^j % 2 = m % 2^(j+1) / 2^j := by
      rw [pow_succ,Nat.mod_mul_right_div_self]
    have c : residue m (j+1) < 1/2 ↔ m % 2^(j+1) < 2^j := by
      rw [residue,div_lt_iff₀ (by positivity),pow_succ (2:ℝ) j,
        show (1:ℝ)/2 * (2^j*2) = 2^j by ring]
      norm_cast
    have d : m / 2^j % 2 < 1 ↔ m % 2^(j+1) < 2^j := by
      rw [a,Nat.div_lt_iff_lt_mul (by positivity),one_mul]
    simp only [digit,c,bit,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
    have z := Nat.mod_two_eq_zero_or_one (m / 2^j)
    split_ifs <;> first | rfl | omega

theorem transition_step (m k : ℕ) :
    (transitions m (k+1) : ℝ) = transitions m k + signal (residue m (k+1)) := by
  rw [transitions,transitions,sum_range_succ,Nat.cast_add,signal,halve,
    digit_bit,digit_bit]
  cases bit m k <;> cases bit m (k+1) <;> norm_num

theorem potentials (m k : ℕ) :
    let F : ℝ := transitions m k
    let T := correction m k
    let x := residue m k
    3*F/20 + lowerCharge x ≤ k-T ∧
    (k:ℝ)-T ≤ F/2 - upperCharge x ∧
    17/20*k+((k:ℝ)-F)/315 + h 0 - h x ≤ T := by
  dsimp only
  induction k with
  | zero => norm_num [transitions,correction,residue,Nat.mod_one,lowerCharge,upperCharge]
  | succ k ih =>
    have hq := unit m (k+1)
    have a := cost_change hq.1 hq.2
    have b := cost_runs hq.1 hq.2
    have c := repeat_step hq.1 hq.2
    have step : correction m (k+1) = correction m k + g (residue m (k+1)) := by
      simp [correction,sum_range_succ]
    rw [halve] at a b c
    rw [step, transition_step,Nat.cast_succ]
    refine ⟨?_,?_,?_⟩ <;> linarith only [a,b,c,ih.1,ih.2.1,ih.2.2]

/-- Count the changes between successive bits of the k-bit suffix,
including the pair consisting of its last bit and a final zero. -/
theorem stability (m k : ℕ) :
    let F : ℝ := transitions m k
    let T := correction m k
    3*F/20 ≤ k-T ∧ (k:ℝ)-T ≤ F/2 ∧
    ((k:ℝ)-F)/315-1/18 ≤ T-17/20*k ∧
    T-17/20*k ≤ 3*((k:ℝ)-F)/20 := by
  have a := potentials m k
  have b := charge_pos (unit m k).1 (unit m k).2
  have c : h (residue m k) ≤ 1/60 := by
    unfold h
    split_ifs <;> linarith
  have d : h 0 = -7/180 := by norm_num [h]
  dsimp only at a ⊢
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [a.1,a.2.1,a.2.2,b.1,b.2,c,d]

#print axioms pointwise
#print axioms halve
#print axioms bounds
#print axioms perfect
#print axioms alternating
#print axioms repeat_step
#print axioms digit_bit
#print axioms cost_change
#print axioms cost_runs
#print axioms stability

end
end HeapBounds.ShapeCost
