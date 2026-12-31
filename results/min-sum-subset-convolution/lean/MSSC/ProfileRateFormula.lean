import MSSC.ProfileRateEntropy
import MSSC.ProfileRateData

/-! A small arithmetic language for checking linear combinations of binary
logarithms at individual profiles. Bounds are integers in units of 2⁻⁷². -/

namespace MSSC.Edition2.Profile

inductive Formula where
  | int (n : ℕ)
  | log (a b : ℕ)
  | add (x y : Formula)
  | neg (x : Formula)
  | mul (n : ℕ) (x : Formula)

namespace Formula

instance : Add Formula := ⟨add⟩
instance : Neg Formula := ⟨neg⟩
instance : Sub Formula := ⟨fun x y => x + -y⟩

noncomputable def val : Formula → ℝ
  | .int n => n
  | .log a b => lg ((a:ℝ)/b)
  | .add x y => val x + val y
  | .neg x => -val x
  | .mul n x => n*val x

def bound (up : Bool) : Formula → ℤ
  | .int n => n * (Binary.unit:ℤ)
  | .log a b => if a = 0 ∨ b = 0 then 0
                else if up then Binary.high a b else Binary.low a b
  | .add x y => bound up x + bound up y
  | .neg x => -bound (!up) x
  | .mul n x => n * bound up x

theorem encloses (x : Formula) :
    (bound false x:ℝ) ≤ (Binary.unit:ℝ)*x.val ∧
    (Binary.unit:ℝ)*x.val ≤ (bound true x:ℝ) := by
  induction x with
  | int n => simp [bound,val,mul_comm]
  | log a b =>
    by_cases h : a = 0 ∨ b = 0
    · rcases h with h|h <;> simp [bound,val,h,lg]
    simp only [bound,h,ite_false,Bool.false_eq_true,ite_true,val]
    have ha := Nat.pos_of_ne_zero (fun e => h (Or.inl e))
    have hb := Nat.pos_of_ne_zero (fun e => h (Or.inr e))
    exact ⟨Binary.low_le ha hb,Binary.le_high ha hb⟩
  | add x y a b =>
    simp only [bound,val,Int.cast_add,mul_add]
    exact ⟨add_le_add a.1 b.1,add_le_add a.2 b.2⟩
  | neg x a =>
    simp only [bound,val,Bool.not_false,Bool.not_true,Int.cast_neg,mul_neg,neg_le_neg_iff]
    exact ⟨a.2,a.1⟩
  | mul n x a =>
    simp only [bound,val,Int.cast_mul,Int.cast_natCast]
    rw [mul_left_comm]
    exact ⟨mul_le_mul_of_nonneg_left a.1 (by positivity),
      mul_le_mul_of_nonneg_left a.2 (by positivity)⟩

theorem nonpos {x : Formula} (h : bound true x ≤ 0) : x.val ≤ 0 := by
  have a := (encloses x).2.trans (Int.cast_nonpos.mpr h)
  exact nonpos_of_mul_nonpos_right a (by exact_mod_cast (by decide : 0 < Binary.unit))

theorem lt {x y : Formula} (h : bound true x < bound false y) : x.val < y.val := by
  have a := (encloses x).2.trans_lt ((Int.cast_lt.mpr h).trans_le (encloses y).1)
  exact lt_of_mul_lt_mul_left a (by positivity)

@[simp] theorem val_add (x y : Formula) : (x+y).val = x.val + y.val := rfl
@[simp] theorem val_sub (x y : Formula) : (x-y).val = x.val - y.val := by
  change x.val + -y.val = _
  rw [sub_eq_add_neg]
@[simp] theorem val_neg (x : Formula) : (-x).val = -x.val := rfl
@[simp] theorem val_int (n : ℕ) : (int n).val = n := rfl
@[simp] theorem val_log (a b : ℕ) : (log a b).val = lg ((a:ℝ)/b) := rfl
@[simp] theorem val_mul (n : ℕ) (x : Formula) : (mul n x).val = n*x.val := rfl

def ent (a b c : ℕ) : Formula :=
  let s := a+b+c
  mul a (log s a) + mul b (log s b) + mul c (log s c)

@[simp] theorem val_ent (a b c : ℕ) : (ent a b c).val = H a b c := by
  simp only [ent,H,val_add,val_mul,val_log,Nat.cast_add]

def major (a b c u v w : ℕ) : Formula :=
  let s := u+v+w
  mul a (log s u) + mul b (log s v) + mul c (log s w)

@[simp] theorem val_major (a b c u v w : ℕ) :
    (major a b c u v w).val = tangent a b c u v w := by
  simp only [major,tangent,val_add,val_mul,val_log,Nat.cast_add]

end Formula
end MSSC.Edition2.Profile
