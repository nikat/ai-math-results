import ClockSpectra.EqualAffineDerivativeVectors
import ClockSpectra.EqualAffineActions

/-! Exact formulas for the two differentiated commutator factors. -/
namespace ClockSpectra.EqualAffine.Relation.Derivative
open Word Same
variable {P : Rules} {d : Inverse P}

def b (d : Inverse P) := r d * inv (tau d 1)
def omegaV (d : Inverse P) := seed d + applyQ (r d) (seed d)
def input (P : Rules) (i : Int) (a : Bool) :=
  t (i*delta P) * (if a then h else 1)
def side (P : Rules) (i : Int) (a : Bool) :=
  up P (ad (input P i a) (F P))

theorem apply_center {a : Q d} (ha : centerQ a) (v : Vect d) :
    applyQ a v = v := Vect.ext (ha _)

theorem L_swap (d : Inverse P) : L d (swap P)= r d*Tq d (2*period P) := rfl

theorem central2 (d : Inverse P) : centerQ (Tq d (2*period P)) :=
  central_mul d ⟨2,Int.mul_comm ..⟩
theorem central4 (d : Inverse P) : centerQ (Tq d (2*(2*period P))) :=
  central_mul d ⟨4,by omega⟩

theorem double_h (d : Inverse P) : L d (up P h) = b d := by
  change r d * Tq d (2*(-delta P))=r d*inv (tau d 1)
  rw [tau,l,tq_inv,show 2*(-delta P)= -(2*1*delta P) by omega]

theorem double_swap (d : Inverse P) :
    L d (up P (swap P)) = b d*Tq d (2*(2*period P)) := by
  rw [swap,up_cat,L_cat,double_h];rfl

theorem double_F (d : Inverse P) : L d (up P (F P)) = b d * b d := by
  rw [F,up_cat,up_cat,L_cat,L_cat,double_swap]
  change _ * Tq d (2*(2*(-2*period P))) = _
  rw [show 2*(2*(-2*period P))= -2*(2*(2*period P)) by omega]
  exact square_shift _ _ (central4 d)

theorem D_swap (d : Inverse P) : Dv d (swap P)=seed d := by
  rw [swap,D_cat,D_h,D_t,nil,Lean.Grind.AddCommMonoid.add_zero];rfl

theorem D_liftSwap (d : Inverse P) : Dv d (up P (swap P))=seed d := by
  change Dv d ((h*t (-delta P))*t (2*period P))=_
  simp only [D_cat,D_h,D_t,nil,Lean.Grind.AddCommMonoid.add_zero];rfl

theorem D_liftF (d : Inverse P) : Dv d (up P (F P)) =
    seed d + applyQ (b d) (seed d) := by
  rw [F,up_cat,up_cat,D_cat,D_cat,D_liftSwap,double_swap,apply_mul,apply_center (central4 d)]
  change _ + applyQ _ (Dv d (t _)) = _
  rw [D_t,nil,Lean.Grind.AddCommMonoid.add_zero]

theorem L_B (d : Inverse P) : L d (B P)=r d*r d := by
  rw [B,L_ad,L_swap,L,image_up_F]
  change conj (r d * Tq d (2*period P)) (r d*r d) = _
  rw [conj_cat,central2 d,conj_mul,conj_self]

theorem D_B (d : Inverse P) : Dv d (B P)=omegaV d := by
  have hf : Dv d (F P)=omegaV d := by
    rw [F,D_cat,D_cat,D_swap,L_swap,apply_mul,apply_center (central2 d),
      D_t,nil,Lean.Grind.AddCommMonoid.add_zero];rfl
  rw [B,D_ad,←show B P=ad (swap P) (F P) from rfl,L_B,D_swap,hf,
      L_swap,apply_mul,apply_center (central2 d),apply_mul,omegaV,apply_add]
  grind

theorem L_C (d : Inverse P) : L d (C P)=
    r d*r d * conj (b d) (r d*r d) := by
  rw [C,L_cat,L_B,L_ad,L_B,double_swap,conj_cat,central4 d]

theorem D_C (d : Inverse P) :
    Dv d (C P) = omegaV d + applyQ (r d*r d)
      (applyQ (b d) (omegaV d)+(seed d-applyQ (conj (b d) (r d*r d)) (seed d))) := by
  rw [C,D_cat,D_ad,D_B,L_B,D_liftSwap,L_ad,L_B,double_swap,
      apply_mul (b d),apply_center (central4 d),conj_cat,central4 d]

theorem L_input (d : Inverse P) (i : Int) (a : Bool) :
    L d (up P (input P i a)) = tau d (2*i)*(if a then b d else 1) := by
  rw [input,up_cat,L_cat]
  have he : L d (up P (t (i*delta P)))=tau d (2*i) := by
    change Tq d (2*(2*(i*delta P)))=Tq d (2*(2*i)*delta P)
    rw [Int.mul_assoc,Int.mul_assoc]
  rw [he];cases a
  · change _ * Tq d (2*(2*0))=_
    rfl
  · simp only [ite_true,double_h]

theorem D_input (d : Inverse P) (i : Int) (a : Bool) :
    Dv d (up P (input P i a)) = applyQ (tau d (2*i)) (if a then seed d else 0) := by
  rw [input,up_cat,D_cat]
  change Dv d (t (2*(i*delta P))) + applyQ (Tq d (2*(2*(i*delta P)))) _=_
  rw [D_t,Lean.Grind.AddCommMonoid.zero_add,show 2*(2*(i*delta P))=2*(2*i)*delta P by grind]
  change applyQ (tau d (2*i)) _=_
  cases a
  · rw [show up P (if false=true then h else (1:Word)) = t 0 from rfl,D_t];rfl
  · change applyQ _ (Dv d (h*t (-delta P)))=_
    rw [D_cat,D_h,D_t,nil,Lean.Grind.AddCommMonoid.add_zero];rfl

theorem L_side (d : Inverse P) (i : Int) (a : Bool) :
    L d (side P i a)=conj (tau d (2*i)) (b d*b d) := by
  rw [side,up_ad,L_ad,L_input,double_F,conj_cat]
  cases a
  · simp only [Bool.false_eq_true,ite_false,conj_one]
  · simp only [ite_true,conj_mul (b d),conj_self]

theorem D_side (d : Inverse P) (i : Int) (a : Bool) :
    Dv d (side P i a)=applyQ (tau d (2*i)) (seed d+applyQ (b d) (seed d)) := by
  have he : side P i a=ad (up P (input P i a)) (up P (F P)) := up_ad ..
  rw [he,D_ad,←he,L_side,D_input,D_liftF,L_input,apply_mul,apply_conj,back]
  cases a
  · simp only [Bool.false_eq_true,ite_false,apply_one,nil];grind
  · simp only [ite_true,apply_add,apply_mul];grind

theorem side_relation (d : Inverse P) (hp : period P%2=0) (i : Int) :
    ∃ a, Dv d (comm (side P i a) (C P)) = (z d+z d)+(z d+z d)+(z d+z d)+(z d+z d) := by
  obtain ⟨c,hc⟩ := root d (t (i*delta P))
  have he : Flips P (input P i (!c)) true := by
    intro v
    rw [input,ev_cat,prod]
    cases c
    · simp only [Bool.not_false,ite_true];rw [flip_h d,hc,Bool.xor_false]
    · simp only [Bool.not_true,Bool.false_eq_true,ite_false,ev_one,id_eq];exact hc v
  let w := comm (side P i (!c)) (C P)
  have hw : ev P w=id := true_comm d (meet d _ (fixes_conj d he (F_zero d)) hp)
  have ha : area w=16*delta P := by
    rw [show w=comm _ _ from rfl,area_comm]
    simp only [side,C,B,F,swap,x_up,y_up,x_cat,y_cat,x_ad,y_ad,x,y]
    grind
  have hz : image d (G P)=(z d).val := by
    rw [val_z]
    apply same.mpr
    exact strict ((G_true d hp).trans (Z_true d).symm)
      ((x_comm _ _).trans (Z_x P).symm) ((y_comm _ _).trans (Z_y P).symm)
      ((G_area P).trans (Z_area P).symm)
  have hh : raw d w=(z d+z d)+(z d+z d) := by
    apply Vect.ext
    change image d (deriv P w)=_
    rw [deriv_four d hp hw (x_comm _ _) (y_comm _ _) ha,hz]
    rfl
  refine ⟨!c,?_⟩
  change Dv d w=_
  rw [Dv,hh]
  grind

end ClockSpectra.EqualAffine.Relation.Derivative
