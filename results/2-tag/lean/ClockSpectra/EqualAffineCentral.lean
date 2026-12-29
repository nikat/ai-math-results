import ClockSpectra.EqualAffineOrbit

/-! A short lift of the central element. With S the swap, the discrepancy
between F and its S-conjugate B is a product of just two conjugates of R.
This avoids choosing a general decomposition of a word. -/
namespace ClockSpectra.EqualAffine.Relation
open Same Word
variable {P : Rules} {u v : Word} {d : Inverse P}

def discrepancy (P : Rules) := ad (t (period P)) (R P) * R P
def liftedPair (P : Rules) := ad (up P (t (period P))) (B P) * B P
def Z (P : Rules) := comm (up P (F P)) (liftedPair P)
def diff (a b : Q d) : Q d := conj a b * inv b

theorem discrepancy_F (d : Inverse P) :
    ev P (F P) ⋆ ev P (discrepancy P) = ev P (B P) := by
  funext p
  have inj {a b : Mask} (he : ev P (swap P) a = ev P (swap P) b) : a = b := by
    have hv := congrArg (ev P (rev (swap P))) he
    rw [act_cancel d,act_cancel d] at hv
    exact hv
  apply inj
  simp only [discrepancy,B,ad,ev_cat,prod,ev_t]
  rw [act_cancel' d,R_swap d]
  change T _ (ev P (swap P) (T (period P) (T (-period P) _))) = _
  rw [t_comp,show -period P+period P=0 by omega,T_zero,id_eq,R_swap d]
  simp only [F,ev_cat,prod,ev_t,t_comp]
  rw [show -2*period P+period P+period P=0 by omega,T_zero,id_eq,
    show -period P + -period P = -2*period P by omega]

theorem discrepancy_commutes (d : Inverse P) :
    ev P (F P) ⋆ ev P (discrepancy P) = ev P (discrepancy P) ⋆ ev P (F P) := by
  have he : ev P (discrepancy P) = ev P (rev (F P)) ⋆ ev P (B P) := by
    rw [←discrepancy_F d,←Same.assoc,cancel' d,left_id]
  rw [discrepancy_F d,he,Same.assoc,disjoint d (B_one d) (F_zero d),
    ←Same.assoc,cancel' d,left_id]

structure Lifted (P : Rules) (u v : Word) : Prop where
  low : ∀ p, ev P u (prepend false p) = prepend false (ev P v p)
  high : fixes P u true

theorem Lifted.cat {u' v' : Word} (hu : Lifted P u v) (hv : Lifted P u' v') :
    Lifted P (u*u') (v*v') :=
  ⟨fun p => by rw [ev_cat,prod,hu.low,hv.low];rfl,
   fun p => by rw [ev_cat,prod,hu.high,hv.high]⟩

theorem Lifted.adUp (d : Inverse P) (h : Lifted P u v) (w : Word) :
    Lifted P (ad (up P w) u) (ad w v) := by
  constructor
  · intro p
    simp only [ad,ev_cat,prod,←up_rev,lifted d,h.low]
  · intro p
    simp only [ad,ev_cat,prod]
    obtain ⟨a,q,he⟩ := split_input (ev P (up P w) (prepend true p))
    have ha : a = true := (congrFun he 0).symm.trans (fixed_side d _ _)
    subst a
    rw [he,h.high,←he,act_cancel d]

theorem Lifted.inverse (d : Inverse P) (h : Lifted P u v) :
    Lifted P (rev u) (rev v) := by
  constructor
  · intro p
    have he := h.low (ev P (rev v) p)
    rw [act_cancel' d] at he
    rw [←he,act_cancel d]
  · intro p
    exact (congrArg (ev P (rev u)) (h.high p).symm).trans (act_cancel d u _)

theorem Lifted.commUp (d : Inverse P) (h : Lifted P u v) (w : Word) :
    Lifted P (comm (up P w) u) (comm w v) := (h.adUp d w).cat (h.inverse d)

theorem Lifted.trivial (h : Lifted P u v) (he : ev P v = id) : ev P u = id := by
  funext p
  obtain ⟨b,q,rfl⟩ := split_input p
  cases b
  · rw [h.low,he];rfl
  · exact h.high _

theorem lift_B (d : Inverse P) : Lifted P (B P) (R P) := ⟨B_lift d,B_one d⟩

theorem Z_true (d : Inverse P) : ev P (Z P) = id := by
  have he : Lifted P (liftedPair P) (discrepancy P) :=
    ((lift_B d).adUp d _).cat (lift_B d)
  exact (he.commUp d (F P)).trivial (true_comm d (discrepancy_commutes d))

theorem Z_area (P : Rules) : area (Z P) = 16*delta P := by
  rw [Z,area_comm]
  simp only [liftedPair,B,F,swap,x_up,y_up,x_cat,y_cat,x_ad,y_ad,x,y]
  grind

theorem Z_x (P : Rules) : x (Z P) = 0 := x_comm ..
theorem Z_y (P : Rules) : y (Z P) = 0 := y_comm ..

theorem image_up_F (d : Inverse P) :
    image d (up P (F P)) = rotation d * rotation d := by
  change rotation d * Tq d (2*period P) * (rotation d * Tq d (2*period P)) *
    Tq d (2*(-2*period P)) = _
  rw [show 2*(-2*period P) = -2*(2*period P) by omega]
  exact square_shift _ _ (central_mul d ⟨2,by rw [Int.mul_comm]⟩)

theorem image_Z (d : Inverse P) : image d (Z P) =
    conj (rotation d * rotation d) (E d * E d) * inv (E d * E d) := by
  have he : image d (liftedPair P) = E d * E d := by
    rw [liftedPair,image_cat,image_ad,image_B]
    exact congrArg (fun a => a*E d) (central_mul d (i:=2*period P)
      ⟨2,Int.mul_comm ..⟩ (E d))
  rw [Z,comm,image_cat,image_ad,image_inv,image_up_F,he]

theorem Z_center (d : Inverse P) : centerQ (image d (Z P)) := by
  intro a
  refine Quotient.inductionOn a ?_
  intro w
  change conj _ (image d w) = image d w
  rw [commutes,←image_cat,←image_cat]
  apply same.mpr
  apply strict
  · rw [ev_cat,ev_cat,Z_true d,left_id,right_id]
  · simp [Z_x]
  · simp [Z_y]
  · simp [Z_x,Z_y,Int.add_comm]

end ClockSpectra.EqualAffine.Relation
