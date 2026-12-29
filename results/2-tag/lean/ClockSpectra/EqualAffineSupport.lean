import ClockSpectra.EqualAffineQuotient

/-! The normalized pair gives a relator supported on one half of
the tree. Its conjugate lifts the interchange of a shift by the
period and the signed generator. -/
namespace ClockSpectra.EqualAffine.Relation
open Same Word

def swap (P : Rules) := h*t (period P)
def F (P : Rules) := swap P * swap P * t (-2*period P)
def B (P : Rules) := ad (swap P) (F P)
def low (P : Rules) := U P ⋆ T (-pre P)
def high (P : Rules) := T (pre P) ⋆ Uinv P
def fixes (P : Rules) (w : Word) (b : Bool) := ∀ p, ev P w (prepend b p) = prepend b p

variable {P : Rules} {u v : Word} {b : Bool}

theorem t_comp (i j : Int) (p : Mask) : T j (T i p) = T (i+j) p := congrFun (T_add i j) p

theorem low_high (d : Inverse P) (p : Mask) : high P (low P p) = p := by
  unfold low high prod
  rw [t_comp,show -pre P + pre P = 0 by omega,T_zero,id_eq]
  exact congrFun (d.inverse d.vanish).1 p

theorem high_low (d : Inverse P) (p : Mask) : low P (high P p) = p := by
  unfold low high prod
  rw [show U P (Uinv P (T (pre P) p)) = T (pre P) p from congrFun (d.inverse d.vanish).2 _,
    t_comp,show pre P + -pre P = 0 by omega,T_zero];rfl

theorem double_shift (i : Int) (b : Bool) (p : Mask) :
    T (2*i) (prepend b p) = prepend b (T i p) := by
  rw [T_step,show digit (2*i)=false by simp [digit],Bool.xor_false,
    show Same.carry (2*i) b=i by cases b <;> simp [Same.carry] <;> omega]

theorem swap_zero (d : Inverse P) (p : Mask) :
    ev P (swap P) (prepend false p) = prepend true (low P p) := by
  have hp := (d.params d.vanish).1
  rw [swap,ev_cat,ev_t,ev,Same.assoc,T_add,show -delta P + period P = 1-2*pre P by
    unfold period;omega,prod,d.normal]
  change T _ (prepend false (U P p)) = _
  rw [T_step,show digit (1-2*pre P) = true by simp [digit],
    show Same.carry (1-2*pre P) false = -pre P by simp [Same.carry];omega]
  rfl

theorem swap_one (d : Inverse P) (p : Mask) :
    ev P (swap P) (prepend true p) = prepend false (T (period P) (high P p)) := by
  have hp := (d.params d.vanish).1
  rw [swap,ev_cat,ev_t,ev,Same.assoc,T_add,show -delta P + period P = 1-2*pre P by
    unfold period;omega,prod,d.normal]
  change T _ (prepend true (V P p)) = _
  rw [T_step,show digit (1-2*pre P) = true by simp [digit],
    show Same.carry (1-2*pre P) true = 1-pre P by simp [Same.carry];omega,
    ← second]
  change prepend false (T _ (T (post P) (high P p))) = _
  rw [t_comp,show post P + (1-pre P) = period P by unfold period;omega]

theorem inv_swap (d : Inverse P) (p : Mask) :
    ev P (rev (swap P)) (prepend true p) = prepend false (high P p) := by
  have he := swap_zero d (high P p)
  rw [high_low d] at he
  rw [← he,act_cancel d]

theorem F_zero (d : Inverse P) : fixes P (F P) false := by
  intro p
  simp only [F,ev_cat,ev_t,prod]
  rw [swap_zero d,swap_one d,low_high d,show -2*period P = 2*(-period P) by omega,
    double_shift,t_comp,show period P+ -period P=0 by omega,T_zero,id_eq]

theorem F_one (d : Inverse P) (p : Mask) :
    ev P (F P) (prepend true p) =
      prepend true (T (-period P) (low P (T (period P) (high P p)))) := by
  simp only [F,ev_cat,ev_t,prod]
  rw [swap_one d,swap_zero d,show -2*period P = 2*(-period P) by omega,double_shift]

theorem B_one (d : Inverse P) : fixes P (B P) true := by
  intro p
  simp only [B,ad,ev_cat,prod]
  rw [swap_one d,F_zero d,← swap_one d,act_cancel d]

theorem B_zero (d : Inverse P) (p : Mask) :
    ev P (B P) (prepend false p) =
      prepend false (high P (T (-period P) (low P (T (period P) p)))) := by
  simp only [B,ad,ev_cat,prod]
  rw [swap_zero d,F_one d,low_high d,inv_swap d]

def R (P : Rules) := comm (t (period P)) h
def Y (P : Rules) := R P * ad (swap P) (R P)
def C (P : Rules) := B P * ad (up P (swap P)) (B P)

theorem B_lift (d : Inverse P) (p : Mask) :
    ev P (B P) (prepend false p) = prepend false (ev P (R P) p) := by
  rw [B_zero d]
  simp only [R,comm,ad,ev_cat,rev,ev,prod,high,low]
  rw [t_comp,t_comp,t_comp,t_comp,show -pre P + (-period P + pre P) =
    -delta P + (-period P + delta P) by omega]

theorem central (d : Inverse P) : image d (R P) = 1 := by
  apply (same (d := d) (v := 1)).mpr
  refine ⟨by rw [R,x_comm];rfl,by rw [R,y_comm];rfl,B P,?_,B_one d,?_⟩
  · intro p;rw [ev_one,id_eq,B_lift d]
  · change period P * size P (B P) = (0-_)*(1+offset P true)
    simp [B,size,F,R,swap,x,y];grind

theorem R_swap (d : Inverse P) (p : Mask) :
    ev P (swap P) (ev P (R P) p) = T (-period P) (ev P (swap P) (T (period P) p)) := by
  unfold R comm ad swap
  simp only [ev_cat,ev_t,prod]
  rw [act_cancel' d]
  change T (period P) (T (-period P) _) = _
  rw [t_comp,t_comp,show -period P+period P=0 by omega,show period P+ -period P=0 by omega]

theorem Y_zero (d : Inverse P) (hk : period P%2 = 0) : fixes P (Y P) false := by
  intro p
  simp only [Y,ad,ev_cat,prod]
  have inj {a b : Mask} (he : ev P (swap P) a = ev P (swap P) b) : a = b := by
    have hv := congrArg (ev P (rev (swap P))) he
    rw [act_cancel d,act_cancel d] at hv
    exact hv
  apply inj
  rw [act_cancel' d]
  apply inj
  rw [R_swap d,R_swap d,t_comp,show -period P+period P=0 by omega,T_zero,id_eq]
  let z := period P/2
  have hp : period P = 2*z := by unfold z;omega
  have ht : T (period P) (prepend false p) = prepend false (T z p) := by
    rw [hp,double_shift]
  rw [ht,swap_zero d,swap_one d,low_high d,show -period P=2*(-z) by omega,double_shift,
    t_comp,t_comp,show z+(period P+ -z)=period P by omega,swap_zero d,swap_one d,low_high d]

theorem C_low (d : Inverse P) (p : Mask) :
    ev P (C P) (prepend false p) = prepend false (ev P (Y P) p) := by
  simp only [C,Y,ad,ev_cat,prod]
  rw [B_lift d,lifted d,B_lift d,← up_rev,lifted d]

end ClockSpectra.EqualAffine.Relation
