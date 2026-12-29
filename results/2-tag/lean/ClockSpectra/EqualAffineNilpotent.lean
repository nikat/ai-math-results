import ClockSpectra.EqualAffineCentralSquare
import ClockSpectra.EqualAffineActions

/-! Nilpotence for both families of conjugated squares. -/
namespace ClockSpectra.EqualAffine.Relation
open Lean.Grind Word
variable {P : Rules} {d : Inverse P} {a b : Q d}

theorem Reach.liftedWord (ha : Reach d a) : ∃ u, a = image d (up P u) := by
  induction ha with
  | one => exact ⟨t 0,rfl⟩
  | r => exact ⟨h,rfl⟩
  | s =>
    refine ⟨h * t (delta P),?_⟩
    change H d * Tq d (delta P) = H d*Tq d (-delta P)*Tq d (2*delta P)
    rw [m_assoc,tq_add,show -delta P + 2*delta P = delta P by omega]
  | mul _ _ ih jh =>
    obtain ⟨u,rfl⟩ := ih
    obtain ⟨v,rfl⟩ := jh
    exact ⟨u*v,rfl⟩
  | inv _ ih =>
    obtain ⟨u,rfl⟩ := ih
    exact ⟨rev u,by rw [up_rev,image_inv]⟩

theorem one_square (ha : Reach d a) (v : Vect d) :
    changeQ (conj a (r d*r d)) (changeQ (r d*r d) v)=0 := by
  obtain ⟨u,rfl⟩ := ha.liftedWord
  let fn := fun w => changeQ (conj (image d (up P u)) (r d*r d)) (changeQ (r d*r d) w)
  have hadd (x y : Vect d) (hx : fn x = 0) (hy : fn y = 0) : fn (x+y) = 0 := by
    unfold fn at *
    rw [change_add,change_add,hx,hy];grind
  have hneg (x : Vect d) (hx : fn x = 0) : fn (-x) = 0 := by
    unfold fn at *
    rw [change_neg,change_neg,hx];grind
  obtain ⟨v,hv⟩ := v
  induction hv with
  | zero => change changeQ _ (changeQ _ (0:Vect d)) = 0;rw [change_zero,change_zero]
  | basic q =>
    apply Vect.ext
    change diff (conj (image d (up P u)) (r d*r d))
      (diff (r d*r d) (conj q (E d))) = 1
    exact Quotient.inductionOn q (fun v => square_zero d u v)
  | @mul x y hx hy ih jh =>
    exact hadd ⟨x,hx⟩ ⟨y,hy⟩ ih jh
  | @neg x hx ih =>
    exact hneg ⟨x,hx⟩ ih

theorem pp (d : Inverse P) {a b : Q d} (ha : Reach d a) (hb : Reach d b) (v : Vect d) :
    changeQ (conj a (r d*r d)) (changeQ (conj b (r d*r d)) v) = 0 := by
  have hx := congrArg (applyQ b) (one_square (hb.inv.mul ha) (applyQ (inv b) v))
  rw [apply_change,←conj_cat,right_cancel,apply_zero] at hx
  rw [change_conj b];exact hx

/-- Conjugation by the first letter switches the two lifted generators
and inverts them, as operators on the abelian module. -/
def Mirror (a b : Q d) := ∀ v, applyQ a (applyQ (H d) v) = applyQ (H d) (applyQ b v)

theorem Mirror.mul {c t : Q d} (h : Mirror a b) (k : Mirror c t) :
    Mirror (a*c) (b*t) := by
  intro v;rw [apply_mul,apply_mul,k,h]

theorem Mirror.invOp (h : Mirror a b) : Mirror (inv a) (inv b) := by
  intro v
  have he := h (applyQ (inv b) v)
  rw [apply_cancel] at he
  rw [←he,apply_cancel']

theorem Mirror.swap (h : Mirror a b) : Mirror b a := by
  intro v
  have he := congrArg (applyQ (H d)) (h (applyQ (H d) v))
  rw [apply_H,apply_H] at he
  exact he.symm

theorem Mirror.conjugate {c t : Q d} (h : Mirror a b) (k : Mirror c t) :
    Mirror (conj a c) (conj b t) := (h.mul k).mul h.invOp

theorem mirror_s (d : Inverse P) : Mirror (s d) (inv (r d)) := by
  intro v
  have he : s d = H d * inv (r d) * H d := by
    change H d * Tq d (delta P) = H d * inv (H d * Tq d (-delta P)) * H d
    rw [inv_cat,tq_inv,Int.neg_neg,m_assoc,m_assoc,cancel_left,one_right]
  rw [he,apply_mul,apply_H,apply_mul]

theorem Reach.mirrored (ha : Reach d a) : ∃ b, Reach d b ∧ Mirror a b := by
  induction ha with
  | one => exact ⟨1,.one,fun v => by rw [apply_one,apply_one]⟩
  | r =>
    have hm := (mirror_s d).invOp.swap
    rw [inv_inv] at hm
    exact ⟨_,.inv .s,hm⟩
  | s => exact ⟨_,.inv .r,mirror_s d⟩
  | mul _ _ ih jh =>
    obtain ⟨_,ht,hm⟩ := ih
    obtain ⟨_,hu,hn⟩ := jh
    exact ⟨_,ht.mul hu,hm.mul hn⟩
  | inv _ ih =>
    obtain ⟨_,ht,hm⟩ := ih
    exact ⟨_,ht.inv,hm.invOp⟩

theorem Mirror.change (h : Mirror a b) (v : Vect d) :
    changeQ a (applyQ (H d) v) = applyQ (H d) (changeQ b v) := by
  rw [changeQ,changeQ,apply_sub,h]

theorem mirror_sq (h : Mirror a b) :
    Mirror (conj a (s d*s d)) (inv (conj b (r d*r d))) := by
  rw [←conj_inv,inv_cat]
  exact h.conjugate ((mirror_s d).mul (mirror_s d))

theorem inv_pair (h : ∀ v, changeQ a (changeQ b v) = 0) (v : Vect d) :
    changeQ (inv a) (changeQ (inv b) v) = 0 := by
  have he : changeQ (inv b) v = -changeQ b (applyQ (inv b) v) := by
    rw [changeQ,changeQ,apply_cancel];grind
  rw [he,change_neg]
  let w := changeQ b (applyQ (inv b) v)
  have hw : applyQ a w = w := by
    have hg : changeQ a w = 0 := h _
    rw [changeQ] at hg;grind
  have h' : applyQ (inv a) w = w := (congrArg (applyQ (inv a)) hw.symm).trans (apply_cancel' ..)
  change -changeQ (inv a) w = 0
  rw [changeQ,h'];grind

theorem qq (d : Inverse P) {a b : Q d} (ha : Reach d a) (hb : Reach d b) (v : Vect d) :
    changeQ (conj a (s d*s d)) (changeQ (conj b (s d*s d)) v) = 0 := by
  obtain ⟨u,hu,hx⟩ := ha.mirrored
  obtain ⟨w,hw,hy⟩ := hb.mirrored
  rw [←apply_H v,(mirror_sq hy).change,(mirror_sq hx).change,
    inv_pair (pp d hu hw),apply_zero]
end ClockSpectra.EqualAffine.Relation
