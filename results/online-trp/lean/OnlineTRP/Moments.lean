module

public import OnlineTRP.Law
public import OnlineTRP.Phase

/-! Two scalar kernels that suffice for every old score, together with their moments. -/

@[expose] public section
noncomputable section

namespace OnlineTRP

def aKernel (z u : ℝ) : ℝ :=
  B*(2*z-1)+V-2*max (z-s) 0 - (if u ≤ z then 2*(s-z)+2*u else 0)

def cKernel (z u : ℝ) : ℝ :=
  min (B*(2*z-1)+V) (B*z-1) - (if u ≤ z then 2*u else 0) - debt 1 (1+2*u) z

namespace Law

variable {ι : Type*} [Fintype ι] (l : Law ι)

def A (z : ℝ) : ℝ :=
  B*(2*z-1)+V-2*max (z-s) 0 - 2*(s-z)*l.F z - l.L z

def J (z : ℝ) : ℝ :=
  let x := (B*(1+z)/(B-V)-1)/2
  B*(1+z)*l.F x - (B-V)*(l.F x+l.L x)

def C (z : ℝ) : ℝ :=
  min (B*(2*z-1)+V) (B*z-1) - l.L z - l.J z

theorem avg_debt (z : ℝ) :
    l.avg (fun u => debt 1 (1+2*u) z) = l.J z := by
  let x := (B*(1+z)/(B-V)-1)/2
  have hpos : 0 < B-V := by norm_num [B, V]
  unfold J F L
  dsimp only
  rw [← l.avg_add, ← l.avg_mul, ← l.avg_mul, ← l.avg_sub]
  apply l.avg_congr
  intro u _ _
  have hiff : u ≤ x ↔ (1+2*u)*(B-V) ≤ B*(1+z) := by
    rw [← le_div_iff₀ hpos]
    unfold x
    constructor <;> intro h <;> linarith
  change debt 1 (1+2*u) z =
    B*(1+z)*(if u ≤ x then 1 else 0) -
    (B-V)*((if u ≤ x then 1 else 0) + (if u ≤ x then 2*u else 0))
  unfold debt
  by_cases hu : u ≤ x
  · rw [ite_eq_left hu, ite_eq_left hu, max_eq_right (sub_nonneg.mpr (hiff.mp hu))]
    ring
  · rw [ite_eq_right hu, ite_eq_right hu, max_eq_left (sub_nonpos.mpr (le_of_not_ge (mt hiff.mpr hu)))]
    ring

theorem avg_aKernel (z : ℝ) : l.avg (aKernel z) = l.A z := by
  unfold A F L
  rw [← l.avg_mul, ← l.avg_const (B*(2*z-1)+V-2*max (z-s) 0),
    ← l.avg_sub, ← l.avg_sub]
  apply l.avg_congr
  intro u _ _
  unfold aKernel
  by_cases hu : u ≤ z <;> simp only [hu, ite_true, ite_false] <;> ring

theorem avg_cKernel (z : ℝ) : l.avg (cKernel z) = l.C z := by
  unfold C L
  rw [← l.avg_debt, ← l.avg_const (min (B*(2*z-1)+V) (B*z-1)),
    ← l.avg_sub, ← l.avg_sub]
  rfl

end Law

/-- For each finite list of needed thresholds one common cut law works. -/
def HasCutLaws : Prop :=
  ∀ Z : Finset ℝ, ∃ (ι : Type) (_ : Fintype ι) (l : Law ι),
    (∀ z ∈ Z, 1/2 ≤ z → z ≤ 1 → 0 ≤ l.A z) ∧
    (∀ z ∈ Z, s ≤ z → z ≤ 1 → 0 ≤ l.C z) ∧
    0 ≤ l.C 1 ∧
    (B-V)*(2*(788/1000)*l.F (788/1000) - l.L (788/1000)) ≤ B*(27/100)

end OnlineTRP

