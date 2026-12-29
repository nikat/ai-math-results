import ClockSpectra.EqualAffineCentralOrbit

/-! The square-zero identity for conjugates of the lifted square. -/
namespace ClockSpectra.EqualAffine.Relation
open Same Word
variable {P : Rules} {u v : Word} {d : Inverse P}

theorem comm_preserves (d : Inverse P) (u v : Word) : Flips P (comm u v) false := by
  obtain ⟨a,ha⟩ := root d u
  obtain ⟨b,hb⟩ := root d v
  have aux {w : Word} {c : Bool} (hh : Flips P w c) : Flips P (rev w) c := by
    intro p
    have he := hh (ev P (rev w) p)
    rw [act_cancel' d] at he
    cases c <;> simp at he ⊢ <;> simp [he]
  intro p
  simp only [comm,ad,ev_cat,prod]
  rw [aux hb _,aux ha _,hb _,ha _]
  cases a <;> cases b <;> simp

theorem fixed_comm (d : Inverse P) (hu : fixes P u false) (hv : Flips P v false) :
    fixes P (comm u v) false := by
  intro p
  obtain ⟨a,q,he⟩ := split_input (ev P v (prepend false p))
  have ha : a = false := (congrFun he 0).symm.trans (hv _)
  subst a
  simp only [comm,ad,ev_cat,prod]
  rw [hu,he,show ev P (rev u) (prepend false q) = prepend false q from
    (congrArg (ev P (rev u)) (hu q).symm).trans (act_cancel d u _),←he,act_cancel d]

theorem vanish_comm (d : Inverse P) (hu : ev P (comm u v) = id) (hv : x v = 0)
    (hw : y v = 0) : image d (comm u v) = 1 := by
  apply (same (v:=1)).mpr
  apply strict
  · rw [hu,ev_one]
  · rw [x_comm];rfl
  · rw [y_comm];rfl
  · rw [area_comm,hv,hw];simp; rfl

theorem square_on_flips (d : Inverse P) (hu : Flips P u true) (v : Word) :
    diff (conj (image d (up P u)) (rotation d * rotation d))
      (diff (rotation d * rotation d) (conj (image d (up P v)) (E d))) = 1 := by
  have hv : Flips P (ad v (R P)) false := by
    have hd := comm_preserves d (t (period P)) h
    obtain ⟨b,hb⟩ := root d v
    have hh (p) : ev P (rev v) p 0 = (p 0 ^^ b) := by
      have he := hb (ev P (rev v) p)
      rw [act_cancel' d] at he
      cases b <;> simp at he ⊢ <;> simp [he]
    intro p
    simp only [ad,R,ev_cat,prod,hh]
    rw [hd _,hb _]
    cases b <;> simp
  have he := disjoint d (fixes_conj d hu (F_zero d)) (fixed_comm d (F_zero d) hv)
  have ht := ((((lift_B d).adUp d v).commUp d (F P)).commUp d (ad u (F P))).trivial
    (true_comm d he)
  have hz := vanish_comm d ht (x_comm ..) (y_comm ..)
  simp only [up_ad,comm,image_cat,image_ad,image_inv,image_up_F,image_B] at hz
  exact hz

theorem square_zero (d : Inverse P) (u v : Word) :
    diff (conj (image d (up P u)) (rotation d * rotation d))
      (diff (rotation d * rotation d) (conj (image d v) (E d))) = 1 := by
  obtain ⟨w,he⟩ := orbit_lift d v
  rw [he]
  obtain ⟨b,hb⟩ := root d u
  cases b
  · have hf : Flips P (u*h) true := by
      intro p
      rw [ev_cat,prod,flip_h d,hb,Bool.xor_false]
    have ht := square_on_flips d hf w
    have hc : conj (rotation d) (rotation d * rotation d) = rotation d * rotation d := by
      rw [conj_mul,conj_self]
    rw [up_cat,image_cat,conj_cat,show image d (up P h) = rotation d from rfl,hc] at ht
    exact ht
  · exact square_on_flips d hb w

end ClockSpectra.EqualAffine.Relation
