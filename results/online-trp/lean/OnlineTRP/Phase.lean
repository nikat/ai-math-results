module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Phase algebra for online weighted k-TRP

At phase start H, mB is B*H times the normalized cap m. The derived
threshold bB is mB - (B-1)*H. The next start is R = r*H.
Thus c is a route length, d a depot distance, x an offline completion
time, and e an activation time. No division by H is required.
-/

@[expose] public section
noncomputable section

namespace OnlineTRP

def B : ℝ := 23768656 / 10000000
def K : ℝ := B + 1
def V : ℝ := 3257 / 100000
def s : ℝ := 55966 / 100000

def mB (H d : ℝ) : ℝ :=
  max (B * H) (min ((2*B-2)*H - (B-2)*d) ((2*B-1-V)*H - B*d))

def bB (H d : ℝ) : ℝ := mB H d - (B-1)*H

def tD (H d : ℝ) : ℝ := max (2*s*H-d) d

def W (H d c : ℝ) : ℝ :=
  min (B*c) (mB H d) - min (B*c) (bB H d) + min c (tD H d)

def active (H d x : ℝ) : ℝ := min (B*x) (bB H d) - H

def debt (H R d : ℝ) : ℝ := max 0 (B*(H+d) - R*(B-V))

def lower (R e : ℝ) : ℝ := min (B*e-R) (max 0 ((B-1-V)*R-B*e))

def ψ (R e : ℝ) : ℝ := B*e-R-max 0 (2*B*e-R*(B-V))

def mark (H R d c : ℝ) : Prop := B*c ≤ mB H d ∧ c+d ≤ R-H

def oldScore (H R d c : ℝ) : ℝ := by
  classical
  exact W H d c -
    (if mark H R d c then c else tD H d + (R-H) + debt H R d)

def freshScore (H R e : ℝ) : ℝ :=
  if 100*e ≤ 127*H then ψ R e else 0

def oldGain (H R d c x : ℝ) : ℝ := by
  classical
  exact (if mark H R d c then K*x - (H+c) else active R d x) - active H d x

theorem Bpos : 0 < B := by norm_num [B]

variable {H R d x y c e : ℝ}

theorem b_le_m (hH : 0 ≤ H) : bB H d ≤ mB H d :=
  sub_le_self _ (mul_nonneg (by norm_num [B]) hH)

theorem m_lower (H d : ℝ) : B*H ≤ mB H d := le_max_left _ _

theorem m_upper (hd : d ≤ H) : mB H d ≤ (2*B-2)*H - (B-2)*d := by
  unfold mB
  apply max_le
  · norm_num [B] at *; linarith
  · exact min_le_left _ _

theorem m_return (hd : d ≤ H) : mB H d + B*d ≤ 2*B*H := by
  have hm := m_upper hd
  norm_num [B] at *; linarith

theorem routeMono (hH : 0 ≤ H) (hxy : x ≤ y) : W H d x ≤ W H d y := by
  have hb : bB H d ≤ mB H d := b_le_m hH
  have hB : B*x ≤ B*y := mul_le_mul_of_nonneg_left hxy Bpos.le
  unfold W
  apply add_le_add
  · rcases le_total (bB H d) (B*x) with h | h
    · rw [min_eq_right h, min_eq_right (h.trans hB)]
      have hh : min (B*x) (mB H d) ≤ min (B*y) (mB H d) :=
        le_min ((min_le_left _ _).trans hB) (min_le_right _ _)
      linarith
    · rw [min_eq_left h, min_eq_left (h.trans hb), sub_self]
      exact sub_nonneg.mpr (le_min (min_le_left _ _) ((min_le_right _ _).trans hb))
  · exact le_min ((min_le_left _ _).trans hxy) (min_le_right _ _)

theorem tD_le_mB (hH : 0 < H) (hd : 0 ≤ d) (hdH : d ≤ H) :
    B * tD H d ≤ mB H d := by
  unfold tD
  rcases le_total (2*s*H-d) d with h | h
  · rw [max_eq_right h]
    exact (mul_le_mul_of_nonneg_left hdH Bpos.le).trans (m_lower H d)
  · rw [max_eq_left h]
    unfold mB
    refine le_trans (le_min ?_ ?_) (le_max_right _ _)
    · norm_num [B,s] at *; linarith
    · norm_num [B,V,s] at *; linarith

/-- A deferred request keeps its capped credit up to the phase debt. -/
theorem transfer (hH : 0 ≤ H) (hd : d ≤ H) (hr : 2*H ≤ R) :
    mB H d - debt H R d ≤ bB R d := by
  have hd0 : 0 ≤ debt H R d := le_max_left _ _
  have hd1 : B*(H+d) - R*(B-V) ≤ debt H R d := le_max_right _ _
  have hm : mB H d + (B-1)*R - debt H R d ≤ mB R d := by
    refine le_trans (le_min ?_ ?_) (le_max_right (B*R)
      (min ((2*B-2)*R - (B-2)*d) ((2*B-1-V)*R - B*d)))
    · have hu := m_upper hd
      norm_num [B,V] at *; linarith
    · have hu : mB H d ≤ (2*B-1-V)*R - B*d - (B-1)*R + debt H R d := by
        unfold mB
        apply max_le
        · norm_num [B,V] at *; linarith
        · refine le_trans (min_le_right _ _) ?_
          norm_num [B,V] at *; linarith
      linarith
  unfold bB
  linarith

/-- Lower bound for the potential of a newly active request. -/
theorem activation (hR : 0 ≤ R) (hd : d ≤ e) (_he : e ≤ R) (hx : e ≤ x) :
    lower R e ≤ active R d x := by
  have h₁ : lower R e ≤ B*e-R := min_le_left _ _
  have h₂ : lower R e ≤ max 0 ((B-1-V)*R-B*e) := min_le_right _ _
  have hp : lower R e + R ≤ B*x := by
    linarith only [h₁,mul_le_mul_of_nonneg_left hx Bpos.le]
  have hm : lower R e + B*R ≤ mB R d := by
    rcases le_total ((B-1-V)*R-B*e) 0 with h | h
    · rw [max_eq_left h] at h₂
      linarith [m_lower R d]
    · rw [max_eq_right h] at h₂
      refine le_trans (le_min ?_ ?_) (le_max_right (B*R)
        (min ((2*B-2)*R - (B-2)*d) ((2*B-1-V)*R - B*d)))
      · rcases le_total (2*e) R with h' | h' <;>
          norm_num [B,V] at * <;> linarith
      · norm_num [B,V] at *; linarith
  have hb : lower R e + R ≤ bB R d := by
    unfold bB
    linarith
  have h := le_min hp hb
  unfold active
  linarith

theorem first_nonneg (hH : 0 ≤ H) (hd : d ≤ H) (hx : H ≤ x) :
    0 ≤ active H d x := by
  apply le_trans _ (activation hH hd (le_refl H) hx)
  exact le_min (by norm_num [B] at *; linarith) (le_max_left _ _)

theorem active_cap (_hH : 0 ≤ H) (hx : 0 ≤ x) : active H d x ≤ K*x - H := by
  have hb := min_le_left (B*x) (bB H d)
  unfold active K
  linarith

theorem freshStep (_hH : 0 ≤ H) (hR : 0 ≤ R) (hr : R ≤ 3*H)
    (hd : d ≤ e) (he : e ≤ R) (hx : e ≤ x) :
    freshScore H R e ≤ active R d x := by
  apply le_trans _ (activation hR hd he hx)
  unfold freshScore
  split
  · unfold ψ lower
    have hp := le_max_left (0 : ℝ) (2*B*e-R*(B-V))
    have hq := le_max_right (0 : ℝ) (2*B*e-R*(B-V))
    apply le_min
    · linarith
    · refine le_trans ?_ (le_max_right _ _)
      linarith
  · unfold lower
    apply le_min
    · norm_num [B] at *; linarith
    · exact le_max_left _ _

theorem marked (H d x c : ℝ) :
    W H d x - c ≤ K*x - (H+c) - active H d x := by
  have hm := min_le_left (B*x) (mB H d)
  have ht := min_le_left x (tD H d)
  unfold W K active
  linarith

theorem deferred (hH : 0 ≤ H) (hd : d ≤ H) (hr : 2*H ≤ R) :
    W H d x - (tD H d + (R-H) + debt H R d) ≤
    active R d x - active H d x := by
  have h := transfer hH hd hr
  have ht := min_le_right x (tD H d)
  have hx : min (B*x) (mB H d) - debt H R d ≤ min (B*x) (bB R d) := by
    apply le_min
    · linarith [min_le_left (B*x) (mB H d), show 0 ≤ debt H R d from le_max_left _ _]
    · linarith [min_le_right (B*x) (mB H d)]
  unfold W active
  linarith

theorem oldStep (hH : 0 ≤ H) (hd : d ≤ H) (hr : 2*H ≤ R) :
    oldScore H R d c + (W H d x - W H d c) ≤ oldGain H R d c x := by
  classical
  by_cases h : mark H R d c
  · simp only [oldScore, oldGain, ite_eq_left h]
    linarith [marked H d x c]
  · simp only [oldScore, oldGain, ite_eq_right h]
    linarith [deferred (x := x) hH hd hr]

end OnlineTRP

