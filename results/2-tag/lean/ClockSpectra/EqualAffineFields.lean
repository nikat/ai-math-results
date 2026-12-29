import ClockSpectra.EqualAffineMixed
import ClockSpectra.EqualAffineUltimate

/-! Identification of paired vectors for the two square operators. -/
namespace ClockSpectra.EqualAffine.Relation
open Lean.Grind
variable {P : Rules} {d : Inverse P}

theorem pc (d : Inverse P) (j i : Int) :
    (sys d).P j ((sys d).E i+(sys d).F i) = (sys d).z := by
  have he := p_any (Reach.tau d j) (Reach.tau d i)
  rw [apply_add,change_add] at he
  change changeQ (p d j)
    (applyQ (tau d i) (seed d) + applyQ (tau d i) (applyQ (r d) (seed d))) = z d + z d
  unfold seed p
  simp only [apply_add,change_add]
  grind

theorem qc_shift (d : Inverse P) (j i : Int) :
    changeQ (q d j) (applyQ (tau d i) (applyQ (s d) (seed d))) =
    changeQ (q d j) (applyQ (tau d (i-1)) (applyQ (r d) (seed d))) := by
  let a := tau d i * inv (s d)
  let b := conj (inv a * tau d j) (s d*s d)
  have hp : changeQ b (changeQ (r d*r d) (seed d)) = 0 := by rw [p_seed,change_z]
  have hq : changeQ b (changeQ (s d*s d) (seed d)) = 0 := by
    rw [q_seed_twice,change_neg,change_z];grind
  have he : changeQ b (applyQ (s d*s d) (seed d)) =
      changeQ b (applyQ (r d*r d) (seed d)) := by
    change changeQ b (applyQ _ _ - seed d)=0 at hp hq
    rw [change_sub] at hp hq
    grind
  have h (v : Vect d) : applyQ a (changeQ b v) = changeQ (q d j) (applyQ a v) := by
    unfold b q
    rw [apply_change,← conj_cat,right_cancel]
  have ht := congrArg (applyQ a) he
  have es : a * (s d*s d) = tau d i * s d := by unfold a;rw [m_assoc,left_cancel]
  have er : a * (r d*r d) = tau d (i-1) * r d := by
    unfold a
    rw [← m_assoc,← rs,inv_cat,m_assoc (tau d i),m_assoc (inv (tau d 1)),cancel_left,one_right,
      tau_inv,tau_add,Int.sub_eq_add_neg]
  rw [h,h,← apply_mul,← apply_mul,es,er,apply_mul,apply_mul] at ht
  exact ht

theorem qc (d : Inverse P) (j i : Int) :
    (sys d).Q j ((sys d).E i+(sys d).F (i-1)) = -(sys d).z := by
  have he := q_any (Reach.tau d j) (Reach.tau d i)
  rw [apply_add,change_add] at he
  change changeQ (q d j)
    (applyQ (tau d i) (seed d) + applyQ (tau d (i-1)) (applyQ (r d) (seed d))) = -(z d + z d)
  rw [change_add,← qc_shift]
  unfold seed q
  simp only [apply_add,change_add]
  grind

end ClockSpectra.EqualAffine.Relation
