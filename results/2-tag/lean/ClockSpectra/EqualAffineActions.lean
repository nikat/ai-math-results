import ClockSpectra.EqualAffineVectors
import ClockSpectra.EqualAffineCentral
import ClockSpectra.EqualAffineReversal

/-! The operators on the module of conjugates. -/
namespace ClockSpectra.EqualAffine.Relation
open Lean.Grind Word
variable {P : Rules} {d : Inverse P}

def r (d : Inverse P) := rotation d
def s (d : Inverse P) := H d * Tq d (delta P)
def l (d : Inverse P) (i : Int) := Tq d (i * delta P)
def tau (d : Inverse P) (i : Int) := l d (2*i)
def p (d : Inverse P) (i : Int) := conj (tau d i) (r d * r d)
def q (d : Inverse P) (i : Int) := conj (tau d i) (s d * s d)
def z (d : Inverse P) : Vect d := changeQ (r d * r d) (e d + e d)
def seed (d : Inverse P) := e d + e d

@[simp] theorem val_z (d : Inverse P) : (z d).val = image d (Z P) := (image_Z d).symm
@[simp] theorem apply_z (a : Q d) : applyQ a (z d) = z d := by
  apply Vect.ext
  rw [val_apply,val_z,commutes,←commutes.mp (Z_center d a)]
@[simp] theorem apply_zero (a : Q d) : applyQ a 0 = 0 := by
  apply Vect.ext;rw [val_apply,Vect.val_zero,conj,one_right,cancel_right]
@[simp] theorem change_zero (a : Q d) : changeQ a 0 = 0 := by
  rw [changeQ,apply_zero];grind
theorem change_add (a : Q d) (v w : Vect d) :
    changeQ a (v+w) = changeQ a v + changeQ a w := by
  unfold changeQ;rw [apply_add];grind
theorem change_sub (a : Q d) (v w : Vect d) :
    changeQ a (v-w) = changeQ a v - changeQ a w := by
  unfold changeQ;rw [apply_sub];grind
theorem change_neg (a : Q d) (v : Vect d) :
    changeQ a (-v) = -changeQ a v := by
  unfold changeQ;rw [apply_neg];grind
@[simp] theorem change_z (a : Q d) : changeQ a (z d) = 0 := by
  rw [changeQ,apply_z];grind
@[simp] theorem apply_cancel (a : Q d) (v : Vect d) :
    applyQ a (applyQ (inv a) v) = v := by rw [← apply_mul,cancel_right,apply_one]
@[simp] theorem apply_cancel' (a : Q d) (v : Vect d) :
    applyQ (inv a) (applyQ a v) = v := by rw [← apply_mul,cancel_left,apply_one]
@[simp] theorem apply_H (v : Vect d) : applyQ (H d) (applyQ (H d) v) = v := by
  rw [← apply_mul];exact Vect.ext (Span.central v.2)
@[simp] theorem apply_He (d : Inverse P) : applyQ (H d) (e d) = e d :=
  Vect.ext (H_fixes d)
@[simp] theorem apply_Hseed (d : Inverse P) : applyQ (H d) (seed d) = seed d := by
  rw [seed,apply_add,apply_He]
theorem apply_conj (a b : Q d) (v : Vect d) :
    applyQ (conj a b) v = applyQ a (applyQ b (applyQ (inv a) v)) := by
  rw [conj,apply_mul,apply_mul]
theorem change_conj (a b : Q d) (v : Vect d) :
    changeQ (conj a b) v = applyQ a (changeQ b (applyQ (inv a) v)) := by
  rw [changeQ,changeQ,apply_conj,apply_sub,apply_cancel]
theorem apply_change (a b : Q d) (v : Vect d) :
    applyQ a (changeQ b v) = changeQ (conj a b) (applyQ a v) := by
  rw [change_conj,apply_cancel']

@[simp] theorem l_zero (d : Inverse P) : l d 0 = 1 := by rw [l,Int.zero_mul];rfl
@[simp] theorem tau_zero (d : Inverse P) : tau d 0 = 1 := by rw [tau,Int.mul_zero,l_zero]
@[simp] theorem p_zero (d : Inverse P) : p d 0 = r d * r d := by rw [p,tau_zero,conj_one]
@[simp] theorem q_zero (d : Inverse P) : q d 0 = s d * s d := by rw [q,tau_zero,conj_one]
theorem l_add (d : Inverse P) (i j : Int) : l d i*l d j = l d (i+j) := by
  unfold l;rw [tq_add,Int.add_mul]
theorem tau_add (d : Inverse P) (i j : Int) : tau d i*tau d j = tau d (i+j) := by
  unfold tau;rw [l_add,Int.mul_add]
theorem l_inv (d : Inverse P) (i : Int) : inv (l d i) = l d (-i) := by
  unfold l;rw [tq_inv,Int.neg_mul]
theorem tau_inv (d : Inverse P) (i : Int) : inv (tau d i) = tau d (-i) := by
  unfold tau;rw [l_inv,Int.mul_neg]
theorem rs (d : Inverse P) : r d * tau d 1 = s d := by
  change H d * Tq d (-delta P) * Tq d _ = _
  rw [m_assoc,tq_add,show -delta P+2*1*delta P = delta P by omega];rfl

inductive Reach (d : Inverse P) : Q d → Prop where
  | one : Reach d 1
  | r : Reach d (Relation.r d)
  | s : Reach d (Relation.s d)
  | mul {a b} : Reach d a → Reach d b → Reach d (a*b)
  | inv {a} : Reach d a → Reach d (Relation.inv a)

inductive M0 (d : Inverse P) : Vect d → Prop where
  | zero : M0 d 0
  | basic (a : Q d) (ha : Reach d a) : M0 d (applyQ a (seed d))
  | add {v w} : M0 d v → M0 d w → M0 d (v+w)
  | neg {v} : M0 d v → M0 d (-v)
end ClockSpectra.EqualAffine.Relation
