import ClockSpectra.EqualAffineNilpotent
import ClockSpectra.EqualAffineM0

/-! All conjugates of the two lifts have the same central increment,
with opposite signs for the two families. -/
namespace ClockSpectra.EqualAffine.Relation
open Same Word Lean.Grind
variable {P : Rules} {d : Inverse P} {a b : Q d}

theorem p_flip (d : Inverse P) {w : Word} (hw : Flips P w true) :
    changeQ (conj (image d (up P w)) (r d*r d)) (e d + applyQ (r d) (e d)) = z d := by
  have hk : period P%2=0 := by
    have := (d.params d.vanish).1
    have := d.odd
    unfold period;omega
  let n := comm (up P (ad w (F P))) (C P)
  have ht : ev P n = id := true_comm d (meet d _ (fixes_conj d hw (F_zero d)) hk)
  have he : image d n = image d (Z P) := by
    apply same.mpr
    apply strict (ht.trans (Z_true d).symm) ((x_comm ..).trans (Z_x P).symm)
      ((y_comm ..).trans (Z_y P).symm)
    rw [Z_area]
    unfold n
    rw [area_comm]
    simp only [C,B,F,swap,x_up,y_up,x_cat,y_cat,x_ad,y_ad,x,y]
    grind
  simp only [n,up_ad,comm,image_cat,image_ad,image_inv,image_C,image_up_F] at he
  apply Vect.ext
  rw [val_z]
  exact he

theorem p_basic (ha : Reach d a) :
    changeQ (conj a (r d*r d)) (e d + applyQ (r d) (e d)) = z d := by
  obtain ⟨u,rfl⟩ := ha.liftedWord
  obtain ⟨b,hb⟩ := root d u
  cases b
  · have hf : Flips P (u*h) true := by
      intro v;rw [ev_cat,prod,flip_h d,hb,Bool.xor_false]
    have ht := p_flip d hf
    have hc : conj (r d) (r d*r d) = r d*r d := by rw [conj_mul,conj_self]
    rw [up_cat,image_cat,conj_cat,show image d (up P h) = r d from rfl,hc] at ht
    exact ht
  · exact p_flip d hb

theorem p_any (ha : Reach d a) (hb : Reach d b) :
    changeQ (conj a (r d*r d)) (applyQ b (e d + applyQ (r d) (e d))) = z d := by
  have hx := congrArg (applyQ b) (p_basic (hb.inv.mul ha))
  rw [apply_change,←conj_cat,right_cancel,apply_z] at hx
  exact hx

theorem q_seed (d : Inverse P) :
    e d + applyQ (s d) (e d) =
      applyQ (H d) (applyQ (inv (r d)) (e d + applyQ (r d) (e d))) := by
  have hx := mirror_s d (e d)
  rw [apply_He] at hx
  rw [apply_add,apply_cancel',apply_add,apply_He,←hx]
  grind

theorem change_inv (a : Q d) (x : Vect d) :
    changeQ (inv a) x = -applyQ (inv a) (changeQ a x) := by
  rw [changeQ,changeQ,apply_sub,apply_cancel'];grind

theorem q_any (ha : Reach d a) (hb : Reach d b) :
    changeQ (conj a (s d*s d)) (applyQ b (e d + applyQ (s d) (e d))) = -z d := by
  obtain ⟨u,hu,hx⟩ := ha.mirrored
  obtain ⟨v,hv,hy⟩ := hb.mirrored
  have hr : Reach d (v*inv (r d)) := hv.mul (.inv .r)
  rw [q_seed,hy _,(mirror_sq hx).change,change_inv,←apply_mul v,p_any hu hr,
    apply_z,apply_neg,apply_z]
end ClockSpectra.EqualAffine.Relation
