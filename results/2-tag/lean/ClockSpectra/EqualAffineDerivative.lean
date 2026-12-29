import ClockSpectra.EqualAffineOrbit

/-! A lift of the commutator with a period shift. Its signed area
multiplies by four on words of zero exponents. -/
namespace ClockSpectra.EqualAffine.Relation
open Word Same
variable {P : Rules}

def deriv (P : Rules) : Word → Word
  | h => B P
  | hi => ad (up P hi) (rev (B P))
  | t _ => 1
  | cat u v => deriv P u * ad (up P u) (deriv P v)

theorem deriv_cat (P : Rules) (u v : Word) :
    deriv P (u*v)=deriv P u * ad (up P u) (deriv P v) := rfl

theorem deriv_image (d : Inverse P) (u v : Word) :
    image d (deriv P (u*v))=image d (deriv P u)*conj (image d (up P u)) (image d (deriv P v)) :=
  rfl

theorem deriv_h (d : Inverse P) : image d (deriv P h)=E d := image_B d
theorem deriv_hi (d : Inverse P) :
    image d (deriv P hi)=conj (inv (rotation d)) (inv (E d)) := by
  rw [deriv,image_ad,image_inv,image_B];rfl
theorem deriv_t (d : Inverse P) (i : Int) : image d (deriv P (t i))=1 := rfl

theorem deriv_x (P : Rules) (w : Word) : x (deriv P w)=2*x w := by
  induction w with
  | h => simp [deriv,B,F,swap,x]
  | hi => simp [deriv,B,F,swap,x]
  | t i => rfl
  | cat u v ih jh => rw [deriv,x_cat,x_ad,ih,jh,x];omega

theorem deriv_y (P : Rules) (w : Word) : y (deriv P w)=0 := by
  induction w with
  | h => simp [deriv,B,F,swap,y];omega
  | hi => simp [deriv,B,F,swap,y];omega
  | t i => rfl
  | cat u v ih jh => rw [deriv,y_cat,y_ad,ih,jh];rfl

theorem deriv_area (P : Rules) (w : Word) :
    area (deriv P w)=4*area w + x w*area (B P) +
        2*delta P*x w*(x w-1)-4*x w*y w := by
  induction w with
  | h => simp [deriv,x,y,area]
  | hi =>
    have hx : x (B P)=2 := deriv_x P h
    have hy : y (B P)=0 := deriv_y P h
    rw [deriv,area_ad,area_rev,x_rev,y_rev,hx,hy,x_up,y_up]
    simp only [x,y,area]
    grind
  | t i => simp [deriv,x,y,area]
  | cat u v ih jh =>
    rw [deriv,area_cat,area_ad,x_ad,y_ad,deriv_x,deriv_x,deriv_y,deriv_y,
      x_up,y_up,ih,jh,x,y,area]
    grind

theorem ad_up_fixes (d : Inverse P) {u : Word} (h : fixes P u true) (w : Word) :
    fixes P (ad (up P w) u) true := by
  intro p
  obtain ⟨a,q,he⟩ := split_input (ev P (up P w) (prepend true p))
  have ha : a=true := (congrFun he 0).symm.trans (fixed_side d _ _)
  subst a
  simp only [ad,ev_cat,prod]
  rw [he,h,←he,act_cancel d]

theorem deriv_high (d : Inverse P) (w : Word) : fixes P (deriv P w) true := by
  induction w with
  | h => exact B_one d
  | hi =>
    apply ad_up_fixes d
    intro p
    exact (congrArg (ev P (rev (B P))) (B_one d p).symm).trans (act_cancel d (B P) _)
  | t i => intro p;rw [deriv,ev_one];rfl
  | cat u v ih jh =>
    intro p
    rw [deriv,ev_cat,prod,ih,ad_up_fixes d jh]

theorem B_low (d : Inverse P) (p : Mask) : ev P (B P) (prepend false p) =
    prepend false (ev P (rev h) (T (-period P) (ev P h (T (period P) p)))) :=
  B_lift d p

theorem deriv_low (d : Inverse P) (w : Word) (p : Mask) :
    ev P (deriv P w) (prepend false p) =
      prepend false (ev P (rev w) (T (-period P) (ev P w (T (period P) p)))) := by
  induction w generalizing p with
  | h => exact B_low d p
  | t i =>
    rw [deriv,ev_one,rev,ev_t,ev_t,t_comp,t_comp,t_comp,
        show period P+(i+(-period P+ -i))=0 by omega,T_zero];rfl
  | hi =>
    have he := B_low d (T (-period P) (ev P (rev h) (T (period P) p)))
    rw [t_comp,show -period P+period P=0 by omega,T_zero,id_eq,act_cancel' d,
      t_comp,show period P+ -period P=0 by omega,T_zero,id_eq] at he
    rw [deriv,ad,ev_cat,ev_cat,prod,prod,lifted d]
    change ev P (rev (up P hi)) (ev P (rev (B P)) (prepend false (ev P (rev h) p)))=_
    rw [←he,act_cancel d,←up_rev,lifted d]
    rfl
  | cat u v ih jh =>
    rw [deriv,ad,ev_cat,ev_cat,ev_cat,prod,prod,prod,ih,lifted d,act_cancel' d,jh,
        t_comp,show -period P+period P=0 by omega,T_zero,id_eq,←up_rev,lifted d]
    rfl

theorem deriv_true (d : Inverse P) {w : Word} (hw : ev P w=id) : ev P (deriv P w)=id := by
  funext p
  obtain ⟨a,q,rfl⟩ := split_input p
  cases a
  · rw [deriv_low d,hw,id_eq,t_comp,show period P+ -period P=0 by omega,T_zero,id_eq]
    rw [←show ev P w q=q by rw [hw];rfl,act_cancel d,hw];rfl
  · exact deriv_high d w _

theorem deriv_four (d : Inverse P) (hk : period P%2=0)
    {w : Word} (hw : ev P w=id) (hx : x w=0) (hy : y w=0)
    (ha : area w=16*delta P) :
    image d (deriv P w) =
      (image d (G P)*image d (G P))*(image d (G P)*image d (G P)) := by
  apply (same (v:=G P*G P*(G P*G P))).mpr
  have h₀ : x (G P)=0 := x_comm _ _
  have h₁ : y (G P)=0 := y_comm _ _
  apply strict
  · simp only [deriv_true d hw,ev_cat,G_true d hk,Same.right_id]
  · simp [deriv_x,hx,h₀]
  · simp [deriv_y,h₁]
  · simp only [deriv_area,ha,hx,hy,area_cat,x_cat,y_cat,h₀,h₁,G_area]
    grind

end ClockSpectra.EqualAffine.Relation
