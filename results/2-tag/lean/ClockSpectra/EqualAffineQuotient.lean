import ClockSpectra.EqualAffineTerms

/-! An equivalence on signed words. An equality carries a lift of
the action discrepancy, supported at input zero. Its signed length
records the discrepancy of areas. -/
namespace ClockSpectra.EqualAffine.Relation
open Same Word

def Rel (P : Rules) (u v : Word) : Prop :=
  x u = x v ∧ y u = y v ∧ ∃ z : Word,
    (∀ p, ev P z (prepend false (ev P v p)) = prepend false (ev P u p)) ∧
    (∀ p, ev P z (prepend true p) = prepend true p) ∧
    period P * size P z = (area v-area u)*(1+offset P true)

variable {P : Rules} {u v w : Word}

theorem strict (he : ev P u = ev P v) (hx : x u = x v) (hy : y u = y v)
    (ha : area u = area v) : Rel P u v := by
  exact ⟨hx,hy,1,by simp [he],by simp,by change period P*size P (t 0) = _;simp [size,x,y,ha]⟩

theorem Rel.refl (P : Rules) (u : Word) : Rel P u u := strict rfl rfl rfl rfl

theorem Rel.symm (d : Inverse P) (hu : Rel P u v) : Rel P v u := by
  obtain ⟨hx,hy,z,lo,hi,ha⟩ := hu
  refine ⟨hx.symm,hy.symm,rev z,fun p => ?_,fun p => ?_,?_⟩
  · rw [← lo,act_cancel d]
  · exact (congrArg (ev P (rev z)) (hi p).symm).trans (act_cancel d z _)
  · rw [size_rev]; grind

theorem Rel.trans (hu : Rel P u v) (hv : Rel P v w) : Rel P u w := by
  obtain ⟨hx,hy,z,lo,hi,ha⟩ := hu
  obtain ⟨hx',hy',t,lo',hi',ha'⟩ := hv
  refine ⟨hx.trans hx',hy.trans hy',t*z,fun p => ?_,fun p => ?_,?_⟩
  · rw [ev_cat,prod,lo',lo]
  · rw [ev_cat,prod,hi',hi]
  · rw [size_cat];grind

theorem Rel.left (hu : Rel P u v) (w : Word) : Rel P (w*u) (w*v) := by
  obtain ⟨hx,hy,z,lo,hi,ha⟩ := hu
  refine ⟨by simp [hx],by simp [hy],z,fun p => lo (ev P w p),hi,?_⟩
  simp only [area_cat,hx,hy];grind

theorem Rel.right (d : Inverse P) (hu : Rel P u v) (w : Word) : Rel P (u*w) (v*w) := by
  obtain ⟨hx,hy,z,lo,hi,ha⟩ := hu
  refine ⟨by simp [hx],by simp [hy],ad (rev (up P w)) z,fun p => ?_,fun p => ?_,?_⟩
  · simp only [ad,ev_cat,rev_rev,prod]
    rw [← lifted d w,act_cancel d,lo,lifted d]
  · simp only [ad,ev_cat,rev_rev,prod]
    have he : ev P (rev (up P w)) (prepend true p) 0 = true := by
      rw [← up_rev];exact fixed_side d _ _
    obtain ⟨b,q,hq⟩ := split_input (ev P (rev (up P w)) (prepend true p))
    have hb : b = true := (congrFun hq 0).symm.trans he
    subst b
    rw [hq,hi,← hq,act_cancel' d]
  · simp only [size_ad,area_cat,hx,hy];grind

def relation (d : Inverse P) : Setoid Word :=
  ⟨Rel P,Rel.refl P,fun h => Rel.symm d h,fun hu hv => hu.trans hv⟩

def Q (d : Inverse P) := Quotient (relation d)

def image (d : Inverse P) (u : Word) : Q d := Quotient.mk (relation d) u

variable {d : Inverse P}

theorem same : image d u = image d v ↔ Rel P u v :=
  ⟨Quotient.exact,fun h => Quotient.sound (s := relation d) h⟩

instance : One (Q d) := ⟨image d 1⟩
instance : Mul (Q d) := ⟨fun a b =>
  Quotient.liftOn₂ a b (fun u v => image d (u*v)) (by
    intro u v u' v' hu hv
    exact same.mpr ((Rel.right d hu v).trans (Rel.left hv u')))⟩

@[simp] theorem image_one (d : Inverse P) : image d 1 = 1 := rfl
@[simp] theorem image_cat (d : Inverse P) (u v : Word) : image d (u*v) = image d u * image d v := rfl

theorem m_assoc (a b c : Q d) : a*b*c = a*(b*c) := by
  refine Quotient.inductionOn₃ a b c ?_
  intro u v w
  apply (same (d := d) (u := u*v*w) (v := u*(v*w))).mpr
  exact strict rfl (by simp;omega) (by simp;omega) (by simp;grind)

@[simp] theorem one_left (a : Q d) : 1*a = a := by
  refine Quotient.inductionOn a ?_
  intro u
  apply (same (d := d) (u := 1*u) (v := u)).mpr
  exact strict (by simp) (by simp [x])
    (by simp [y]) (by simp [area,x,y])

@[simp] theorem one_right (a : Q d) : a*1 = a := by
  refine Quotient.inductionOn a ?_
  intro u
  apply (same (d := d) (u := u*1) (v := u)).mpr
  exact strict (by simp) (by simp [x])
    (by simp [y]) (by simp [area,x,y])

theorem image_cancel (d : Inverse P) (u : Word) : image d u * image d (rev u) = 1 := by
  apply (same (d := d) (u := u*rev u) (v := 1)).mpr
  exact strict (by rw [ev_cat,cancel d,ev_one]) (by simp;change _=(0:Int);omega)
    (by simp;change _=(0:Int);omega) (by simp;change _=(0:Int);grind)

theorem image_cancel' (d : Inverse P) (u : Word) : image d (rev u) * image d u = 1 := by
  simpa using image_cancel d (rev u)

def inv (a : Q d) : Q d :=
  Quotient.liftOn a (fun u => image d (rev u)) (by
    intro u v hu
    have he : image d u = image d v := same.mpr hu
    calc
      _ = image d (rev u) * (image d v * image d (rev v)) := by rw [image_cancel,one_right]
      _ = _ := by rw [← m_assoc,← he,image_cancel',one_left])

@[simp] theorem image_inv (d : Inverse P) (u : Word) : image d (rev u) = inv (image d u) := rfl
@[simp] theorem cancel_right (a : Q d) : a*inv a = 1 := Quotient.inductionOn a (image_cancel d)
@[simp] theorem cancel_left (a : Q d) : inv a*a = 1 := Quotient.inductionOn a (image_cancel' d)
@[simp] theorem inv_inv (a : Q d) : inv (inv a) = a := by
  refine Quotient.inductionOn a ?_
  intro u; exact congrArg (image d) (rev_rev u)

@[simp] theorem inv_cat (a b : Q d) : inv (a*b) = inv b * inv a := by
  refine Quotient.inductionOn₂ a b ?_
  intro u v;rfl

def conj (a b : Q d) := a*b*inv a
@[simp] theorem image_ad (d : Inverse P) (u v : Word) :
    image d (ad u v) = conj (image d u) (image d v) := rfl

theorem conj_cat (a b c : Q d) : conj (a*b) c = conj a (conj b c) := by
  simp [conj,m_assoc]

theorem conj_mul (a b c : Q d) : conj a (b*c) = conj a b * conj a c := by
  unfold conj
  rw [← m_assoc _ _ c,m_assoc (a*b) (inv a),← m_assoc (inv a),← m_assoc (inv a),
    cancel_left,one_left,m_assoc]

end ClockSpectra.EqualAffine.Relation
