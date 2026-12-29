import ClockSpectra.EqualAffineCentral

/-! The lifted conjugators suffice on the orbit of the square. -/
namespace ClockSpectra.EqualAffine.Relation
open Same Word
variable {P : Rules} {d : Inverse P}

def ConeReach (d : Inverse P) (a : Q d) :=
  ∃ u : Word, a = conj (image d (up P u)) (E d)

def Both (d : Inverse P) (a : Q d) :=
  ConeReach d a ∧ ConeReach d (conj (H d) a)

theorem ConeReach.act {a : Q d} (r : ConeReach d a) (v : Word) :
    ConeReach d (conj (image d (up P v)) a) := by
  obtain ⟨u,rfl⟩ := r
  exact ⟨v*u,by rw [up_cat,image_cat,conj_cat]⟩

theorem ConeReach.even {a : Q d} (r : ConeReach d a) {i : Int} (hi : i%2 = 0) :
    ConeReach d (conj (Tq d i) a) := by
  rw [show i = 2*(i/2) by omega]
  exact r.act (t _)

theorem Both.translate {a : Q d} (r : Both d a) (i : Int) :
    ConeReach d (conj (Tq d i) a) := by
  have ho := d.odd
  by_cases e : i%2=0
  · exact r.1.even e
  have hr := r.2.act hi
  have he : inv (rotation d)*H d = Tq d (delta P) := by
    change inv (H d * Tq d (-delta P))*H d = _
    rw [inv_cat,m_assoc,cancel_left,one_right,tq_inv,Int.neg_neg]
  change ConeReach d (conj (inv (rotation d)) (conj (H d) a)) at hr
  rw [←conj_cat,he] at hr
  have he' := hr.even (i:=i-delta P) (by omega)
  rw [←conj_cat,tq_add,show i-delta P + delta P = i by omega] at he'
  exact he'

theorem Both.turn {a : Q d} (r : Both d a) : Both d (conj (H d) a) := by
  refine ⟨r.2,?_⟩
  obtain ⟨u,e⟩ := r.1
  rw [←conj_cat,e,show H d * H d = E d from rfl,orbit_comm d]
  exact ⟨u,rfl⟩

theorem Both.all {a : Q d} (r : Both d a) (v : Word) : Both d (conj (image d v) a) := by
  induction v generalizing a with
  | h => exact r.turn
  | hi =>
    change Both d (conj (inv (H d)) a)
    have he : conj (H d) (conj (H d) a) = a := by
      obtain ⟨u,e⟩ := r.1
      rw [←conj_cat,e];exact orbit_comm d _
    rw [show conj (inv (H d)) a = conj (H d) a from
      (congrArg (conj (inv (H d))) he.symm).trans (unact ..)]
    exact r.turn
  | t i =>
    refine ⟨r.translate i,?_⟩
    have ht := (r.translate (i+delta P)).act h
    change ConeReach d (conj (H d*Tq d (-delta P)) (conj (Tq d (i+delta P)) a)) at ht
    rw [conj_cat,←conj_cat (Tq d _),tq_add,show -delta P + (i+delta P) = i by omega] at ht
    exact ht
  | cat u v ih jh =>
    rw [←show u*v = cat u v from rfl,image_cat,conj_cat]
    exact ih (jh r)

theorem orbit_lift (d : Inverse P) (v : Word) : ConeReach d (conj (image d v) (E d)) := by
  have e : ConeReach d (E d) := ⟨t 0,(conj_one _).symm⟩
  have r : Both d (E d) := ⟨e,by rw [H_fixes];exact e⟩
  exact (r.all v).1
end ClockSpectra.EqualAffine.Relation
