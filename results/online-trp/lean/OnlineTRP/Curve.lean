module

public import OnlineTRP.Discretize
public import OnlineTRP.Moments
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp

/-! A finite-interval invariant for the unnormalized cumulative moments. -/
@[expose] public section
noncomputable section

namespace OnlineTRP.Certificate

def a : ℝ := V/(2*s)
def cut : ℝ := 572960842/1000000000
def q : ℝ := 788/1000
def X (z : ℝ) := (B*(1+z)/(B-V)-1)/2
def first (z : ℝ) := (B+a)*Real.exp ((z-1/2)/s)-B
def second (z : ℝ) := (B-1+first s)*Real.exp ((z-s)/s)-(B-1)
def F₀ (z : ℝ) := if z ≤ s then first z else second z
def A₀ (z f l : ℝ) := B*(2*z-1)+V-2*max (z-s) 0 - 2*(s-z)*f - l
def L₀ (z : ℝ) := A₀ z (F₀ z) 0
def D (z y : ℝ) := (V+B*z)*F₀ y - (B-V)*L₀ y
def J₀ (z : ℝ) := if 1/2 ≤ X z then D z (X z) else 0

def z₀ : ℝ := 2889657/2971082

theorem z₀_eq : z₀ = 1 - 2*V/B := by norm_num [z₀,V,B]

structure Curve (r f g l m : ℝ) where
  F : ℝ → ℝ
  L : ℝ → ℝ
  range : cut ≤ r ∧ r ≤ 1
  init : ∀ z, 1/2 ≤ z → z ≤ cut → F z = F₀ z ∧ L z = L₀ z
  start : 0 < F (1/2) ∧ L (1/2) = F (1/2)
  steps : ValidSteps F L (1/2) r
  old : ∀ z, 1/2 ≤ z → z ≤ r → 0 ≤ A₀ z (F z) (L z)
  late : ∀ z, s ≤ z → z ≤ r → J₀ z ≤ B*z-1 - L z
  fresh : q ≤ r → F q ≤ 721/1000 ∧ 871/1000 ≤ L q
  bounds : f ≤ F r ∧ F r ≤ g ∧ l ≤ L r ∧ L r ≤ m

def Good (r f g l m : ℝ) := Nonempty (Curve r f g l m)

theorem X_le {z : ℝ} (hz : z ≤ 1) : X z ≤ s := by
  unfold X B V s
  norm_num
  linarith

end OnlineTRP.Certificate
