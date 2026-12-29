import ClockSpectra.EqualAffineArea

/-! Conjugation in the quotient. A shift by the period is central,
and all conjugates of the square of the first generator commute. -/
namespace ClockSpectra.EqualAffine.Relation
open Same Word
variable {P : Rules} {d : Inverse P}

@[simp] theorem left_cancel (a b : Q d) : inv a*(a*b) = b := by
  rw [← m_assoc,cancel_left,one_left]
@[simp] theorem right_cancel (a b : Q d) : a*(inv a*b) = b := by
  rw [← m_assoc,cancel_right,one_left]
@[simp] theorem conj_self (a : Q d) : conj a a = a := by simp [conj,m_assoc]
@[simp] theorem conj_one (a : Q d) : conj (1:Q d) a = a := by
  have ho : inv (1:Q d) = 1 := by simpa only [one_right] using cancel_left (1:Q d)
  simp [conj,ho]
@[simp] theorem unact (a b : Q d) : conj (inv a) (conj a b) = b := by
  rw [← conj_cat,cancel_left,conj_one]
@[simp] theorem act_inv (a b : Q d) : conj a (conj (inv a) b) = b := by
  rw [← conj_cat,cancel_right,conj_one]
theorem conj_inv (a b : Q d) : conj a (inv b) = inv (conj a b) := by
  simp [conj,m_assoc]

theorem commutes {a b : Q d} : conj a b = b ↔ a*b=b*a := by
  constructor
  · intro h
    have he := congrArg (fun c => c*a) h
    simpa only [conj,m_assoc,cancel_left,one_right] using he
  · intro h;rw [conj,h,m_assoc,cancel_right,one_right]

def centerQ (a : Q d) := ∀ b, conj a b = b
def Tq (d : Inverse P) (i : Int) := image d (t i)
def H (d : Inverse P) := image d h
def E (d : Inverse P) := H d * H d
def rotation (d : Inverse P) := image d (J P)

theorem tq_add (d : Inverse P) (i j : Int) :
    Tq d i * Tq d j = Tq d (i+j) := by
  apply (same (d := d) (u := t i*t j) (v := t (i+j))).mpr
  exact strict (by simp) (by simp [x]) (by simp [y]) (by simp [area,x,y])

theorem tq_comm (d : Inverse P) (i j : Int) : conj (Tq d i) (Tq d j) = Tq d j := by
  rw [commutes,tq_add,tq_add,Int.add_comm]

theorem tq_inv (d : Inverse P) (i : Int) : inv (Tq d i) = Tq d (-i) := rfl

theorem central_h (d : Inverse P) : conj (Tq d (period P)) (H d) = H d := by
  have he : conj (Tq d (period P)) (H d) * inv (H d) = 1 := central d
  have ht := congrArg (fun a => a * H d) he
  simpa only [m_assoc,cancel_left,one_right,one_left] using ht

theorem central_period (d : Inverse P) : centerQ (Tq d (period P)) := by
  intro a
  refine Quotient.inductionOn a ?_
  intro w
  change conj (Tq d (period P)) (image d w) = image d w
  induction w with
  | h => exact central_h d
  | hi =>
    change conj _ (inv (H d)) = _
    rw [conj_inv,central_h];rfl
  | t i => exact tq_comm d _ _
  | cat u v ih jh => rw [← show u*v = cat u v from rfl,image_cat,conj_mul,ih,jh]

theorem central_mul (d : Inverse P) {i : Int} (hi : period P ∣ i) : centerQ (Tq d i) := by
  have hn (n : Nat) : centerQ (Tq d (period P*n)) := by
    induction n with
    | zero =>
      intro a;rw [Int.natCast_zero,Int.mul_zero,show Tq d 0 = 1 from rfl,conj_one]
    | succ n ih =>
      intro a
      rw [Int.natCast_succ,Int.mul_add,Int.mul_one,← tq_add,conj_cat,central_period d,ih]
  obtain ⟨v,rfl⟩ := hi
  by_cases hv : 0 ≤ v
  · rw [← Int.toNat_of_nonneg hv];exact hn _
  intro a
  have he : period P*v = -(period P*((-v).toNat:Int)) := by
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ -v),Int.mul_neg,Int.neg_neg]
  rw [he,← tq_inv]
  exact (congrArg (conj (inv _)) (hn (-v).toNat a).symm).trans (unact _ _)

theorem square_shift (a : Q d) (i : Int) (hh : centerQ (Tq d i)) :
    a * Tq d i * (a * Tq d i) * Tq d (-2*i) = a*a := by
  have he := commutes.mp (hh a)
  rw [← m_assoc (a*Tq d i),m_assoc a (Tq d i) a,he]
  simp only [m_assoc,tq_add]
  rw [show i+i+ -2*i=0 by omega,show Tq d 0 = 1 from rfl,one_right]

theorem image_F (d : Inverse P) : image d (F P) = E d :=
  square_shift (H d) (period P) (central_period d)

theorem H_fixes (d : Inverse P) : conj (H d) (E d) = E d := by
  unfold E;rw [conj_mul,conj_self]

theorem image_B (d : Inverse P) : image d (B P) = E d := by
  rw [B,image_ad,image_F]
  change conj (H d * Tq d (period P)) (E d) = _
  rw [conj_cat,central_period d,H_fixes]

theorem flip_comm (d : Inverse P) {v : Word} (hv : Flips P v true) :
    conj (E d) (conj (image d v) (E d)) = conj (image d v) (E d) := by
  rw [commutes,← image_F d,← image_ad,← image_cat,← image_cat]
  apply same.mpr
  have he := disjoint d (fixes_conj d hv (F_zero d)) (F_zero d)
  apply strict (by rw [ev_cat,ev_cat];exact he.symm)
  · simp
  · simp
  · simp;grind

theorem orbit_comm (d : Inverse P) (a : Q d) :
    conj (E d) (conj a (E d)) = conj a (E d) := by
  refine Quotient.inductionOn a ?_
  intro u
  obtain ⟨b,hb⟩ := root d u
  cases b
  · have hm : Flips P (u*h) true := by
      intro p;rw [ev_cat,prod,flip_h d,hb,Bool.xor_false]
    have he := flip_comm d hm
    rw [image_cat,conj_cat,show image d h = H d from rfl,H_fixes] at he
    exact he
  · exact flip_comm d hb

end ClockSpectra.EqualAffine.Relation
