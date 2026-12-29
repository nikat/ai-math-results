import ClockSpectra.EqualAffineUltimate

/-!
# Transport of the first two vector families

On the seed a single positive shift acts like the inverse of r.
This places the shifted seed in the invariant span. The double
application of a P operator vanishes there, allowing the inverse
of a square to be expanded integrally.
-/
namespace ClockSpectra.EqualAffine.Relation
open Lean.Grind KModule
variable {P : Rules} {d : Inverse P}

private theorem shift_seed (d : Inverse P) :
    applyQ (l d 1) (seed d) = applyQ (inv (r d)) (seed d) := by
  have he : r d * l d 1 = H d := by
    change H d * Tq d (-delta P) * Tq d (1*delta P) = _
    rw [m_assoc,tq_add,Int.one_mul,Int.add_left_neg,show Tq d 0 = 1 from rfl,one_right]
  have hh : applyQ (r d) (applyQ (l d 1) (seed d)) = seed d := by
    rw [←apply_mul,he,apply_Hseed]
  exact (apply_cancel' (r d) _).symm.trans (congrArg (applyQ (inv (r d))) hh)

private theorem coeff (d : Inverse P) (i : Int) :
    applyQ (l d 1) ((sys d).E i) = applyQ (tau d i) (applyQ (inv (r d)) (seed d)) := by
  rw [←shift_seed]
  change applyQ _ (applyQ (l d _) _) = applyQ (l d _) _
  rw [←apply_mul,←apply_mul,l_add,l_add,Int.add_comm 1]

private theorem coeff_mem (d : Inverse P) (i : Int) :
    M0 d (applyQ (l d 1) ((sys d).E i)) := by
  rw [coeff]
  exact M0.act (Reach.tau d i) (.basic _ (.inv .r))

private theorem inverse_operator (d : Inverse P) (v : Vect d) :
    applyQ (s d) v = applyQ (l d (-1)) (applyQ (inv (r d)) (applyQ (l d 1) v)) := by
  have hh : applyQ (inv (H d)) (applyQ (l d 1) v) =
      applyQ (H d) (applyQ (l d 1) v) := by
    have he := congrArg (applyQ (inv (H d))) (apply_H (applyQ (l d 1) v))
    rw [apply_cancel'] at he
    exact he.symm
  have hr : r d = H d * l d (-1) := by
    change H d * Tq d (-delta P) = H d * Tq d (-1*delta P)
    rw [Int.neg_one_mul]
  rw [hr,inv_cat,apply_mul,apply_cancel,hh,←apply_mul]
  simp [s,l]

private theorem Q_base (d : Inverse P) (v : Vect d)
    (hh : changeQ (p d 0) (changeQ (p d 0) (applyQ (l d 1) v)) = 0) :
    changeQ (q d 0) v = -applyQ (l d (-1)) (changeQ (p d 0) (applyQ (l d 1) v)) := by
  have h : applyQ (q d 0) v =
      applyQ (l d (-1)) (applyQ (inv (p d 0)) (applyQ (l d 1) v)) := by
    rw [p_zero,q_zero,inv_cat,apply_mul,apply_mul,inverse_operator,inverse_operator,
      ←apply_mul (l d 1) (l d (-1)),l_add,Int.add_right_neg,l_zero,apply_one]
  rw [changeQ,h,change_inverse _ _ hh,apply_sub,←apply_mul (l d (-1)) (l d 1),
    l_add,Int.add_left_neg,l_zero,apply_one]
  grind

private theorem moved_coeff (d : Inverse P) (i : Int) :
    (sys d).F i - applyQ (l d 1) ((sys d).E i) =
      changeQ (p d i) (applyQ (l d 1) ((sys d).E i)) := by
  rw [coeff,p,←apply_change,changeQ,apply_mul,apply_cancel,apply_sub]
  rfl

private theorem shift_back (d : Inverse P) (j i : Int) :
    applyQ (inv (tau d j)) ((sys d).E i) = (sys d).E (i-j) := by
  change applyQ _ (applyQ (tau d i) _) = applyQ (tau d _) _
  rw [tau_inv,←apply_mul,tau_add,show -j+i=i-j by omega]

private theorem acted_z (d : Inverse P) (j : Int) :
    applyQ (l d j) (sys d).z = (sys d).z := by
  change applyQ _ (z d + z d) = _
  rw [apply_add,apply_z];rfl

private theorem zero_Q_formula (d : Inverse P)
    (pp : ∀ i j v, M0 d v → changeQ (p d i) (changeQ (p d j) v) = 0)
    (pc : ∀ j i, (sys d).P j ((sys d).E i + (sys d).F i) = (sys d).z) (i : Int) :
    twice ((sys d).Q 0 ((sys d).E i)) = -(sys d).z + applyQ (l d (-1)) ((sys d).C i) := by
  have he := congrArg (changeQ (p d 0)) (moved_coeff d i)
  rw [change_sub,pp _ _ _ (coeff_mem d i)] at he
  have hc := pc 0 i
  change changeQ (p d 0) _ = _ at hc
  rw [change_add] at hc
  have hf : changeQ (p d 0) (applyQ (l d 1) ((sys d).E i)) =
      (sys d).z - changeQ (p d 0) ((sys d).E i) := by grind
  have hq : (sys d).Q 0 ((sys d).E i) =
      -applyQ (l d (-1)) (changeQ (p d 0) (applyQ (l d 1) ((sys d).E i))) :=
    Q_base _ _ (pp _ _ _ (coeff_mem _ _))
  rw [hq,hf,KModule.System.C,twice,twice,apply_sub,apply_sub,acted_z,apply_add]
  change _ = -_ + ((applyQ _ (changeQ (p d 0) _) + applyQ _ (changeQ (p d 0) _)) - _)
  grind

theorem pvector (d : Inverse P)
    (_pp : ∀ i j v, M0 d v → changeQ (p d i) (changeQ (p d j) v) = 0)
    (_pq : ∀ i j v, M0 d v → changeQ (p d i) (changeQ (q d j) v) = 0)
    (_qp : ∀ i j v, M0 d v → changeQ (q d i) (changeQ (p d j) v) = 0)
    (_qq : ∀ i j v, M0 d v → changeQ (q d i) (changeQ (q d j) v) = 0)
    (_pc : ∀ j i, (sys d).P j ((sys d).E i + (sys d).F i) = (sys d).z)
    (j i : Int) : twice ((sys d).P j ((sys d).E i)) =
      (sys d).z + (sys d).L.act (2*j) ((sys d).C (i-j)) := by
  change twice (changeQ (p d j) _) = _ + applyQ (l d (2*j)) _
  rw [p,change_conj,shift_back,KModule.System.C,twice,twice,apply_sub,apply_add,acted_z]
  change _ = (sys d).z + (applyQ (tau d j) (changeQ (p d 0) _) +
    applyQ (tau d j) (changeQ (p d 0) _) - _)
  rw [p_zero]
  grind

theorem qvector (d : Inverse P)
    (pp : ∀ i j v, M0 d v → changeQ (p d i) (changeQ (p d j) v) = 0)
    (_pq : ∀ i j v, M0 d v → changeQ (p d i) (changeQ (q d j) v) = 0)
    (_qp : ∀ i j v, M0 d v → changeQ (q d i) (changeQ (p d j) v) = 0)
    (_qq : ∀ i j v, M0 d v → changeQ (q d i) (changeQ (q d j) v) = 0)
    (pc : ∀ j i, (sys d).P j ((sys d).E i + (sys d).F i) = (sys d).z)
    (j i : Int) : twice ((sys d).Q j ((sys d).E i)) =
      -(sys d).z + (sys d).L.act (2*j-1) ((sys d).C (i-j)) := by
  have h := congrArg (applyQ (l d (2*j))) (zero_Q_formula d pp pc (i-j))
  change applyQ _ (twice (changeQ (q d 0) _)) = _ at h
  rw [twice,apply_add,apply_add,apply_neg,acted_z,←apply_mul (l d (2*j)) (l d (-1)),
    l_add,q_zero] at h
  change twice (changeQ (q d j) _) = _
  rw [q,change_conj,shift_back]
  exact h

end ClockSpectra.EqualAffine.Relation

