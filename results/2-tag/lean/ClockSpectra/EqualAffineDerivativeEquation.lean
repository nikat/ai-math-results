import ClockSpectra.EqualAffineDerivativeReduction

/-! Evaluation of the derivative of the lifted commutator. -/
namespace ClockSpectra.EqualAffine.Relation.Derivative
open Word
variable {P : Rules} {d : Inverse P} {v : Vect d}

theorem comm_value (u w : Word) (ha : First (L d u)) (hb : First (L d w))
    (hu : M0 d (Dv d u)) (hw : M0 d (Dv d w)) :
    Dv d (comm u w)=changeQ (L d u) (Dv d w)-changeQ (L d w) (Dv d u) := by
  have he := ha.conj_diff hb hu
  rw [D_comm,ha.delta hb hw]
  unfold changeQ at he ⊢
  grind

theorem SquareZero.side_first (h : SquareZero d) (i : Int) (a : Bool) :
    First (L d (side P i a)) := by
  rw [L_side,translate_square]
  exact (h.tip _).mul (h.fp _)
theorem SquareZero.C_first (h : SquareZero d) : First (L d (C P)) := by
  rw [L_C,b_conj,←p_zero]
  exact (h.fp 0).mul ((h.tip 0).conjugate (h.fp 1))

theorem SquareZero.side_change (h : SquareZero d) (i : Int) (a : Bool) (hv : M0 d v) :
    changeQ (L d (side P i a)) v =
      changeQ (p d (2*i)) v + changeQ (p d (2*i+1)) v - changeQ (q d (2*i+1)) v := by
  rw [L_side,translate_square,(h.tip _).linear (h.fp _) hv,correction,
      (h.fp _).linear (h.fq _).inv hv,(h.fq _).minus hv];grind

theorem SquareZero.C_change (h : SquareZero d) (hv : M0 d v) :
    changeQ (L d (C P)) v=changeQ (p d 0) v+changeQ (p d 1) v := by
  rw [L_C,b_conj,←p_zero,(h.fp _).linear ((h.tip _).conjugate (h.fp _)) hv,
    (h.tip _).conj_diff (h.fp _) hv]

theorem SquareZero.result (h : SquareZero d) (hp : period P%2=0)
    (pz : ∀ i j, changeQ (p d j) (pair d i) = z d+z d)
    (u : Int) (hu : u%2=0) :
    changeQ (q d (u+1)) (both d)+
      (changeQ (p d 0) (eta d u)+changeQ (p d 1) (eta d u))=0 := by
  obtain ⟨i,rfl⟩ := Int.dvd_of_emod_eq_zero hu
  obtain ⟨a,he⟩ := side_relation d hp i
  have hh (j) : changeQ (p d j) (both d)=(z d+z d)+(z d+z d) := by
    rw [both,change_add,pz,pz]
  rw [comm_value _ _ (h.side_first i a) h.C_first (side_mem d i a) (C_mem d),
      (h.side_first i a).same h.C_small,h.C_first.same (h.side_small i a),
      h.side_change i a (both_mem d),h.C_change (eta_mem _ _),hh,hh] at he
  grind

theorem equation (d : Inverse P) (hp : period P%2=0)
    (pp : ∀ (i j : Int) (v : Vect d), M0 d v → changeQ (p d i) (changeQ (p d j) v)=0)
    (pq : ∀ (i j : Int) (v : Vect d), M0 d v → changeQ (p d i) (changeQ (q d j) v)=0)
    (qp : ∀ (i j : Int) (v : Vect d), M0 d v → changeQ (q d i) (changeQ (p d j) v)=0)
    (qq : ∀ (i j : Int) (v : Vect d), M0 d v → changeQ (q d i) (changeQ (q d j) v)=0)
    (pz : ∀ i j, changeQ (p d j) (pair d i) = z d+z d)
    (u : Int) (hu : u%2=0) :
    changeQ (q d (u+1)) (both d)+
      (changeQ (p d 0) (eta d u)+changeQ (p d 1) (eta d u))=0 := by
  have hz : SquareZero d := by
    constructor
    · intro i
      exact ⟨Reach.p_mem d i,fun x hx j => ⟨pp j i x hx,qp j i x hx⟩,fun x hx => by
        have he := (hx i).1
        unfold changeQ at he;grind⟩
    · intro i
      exact ⟨Reach.q_mem d i,fun x hx j => ⟨pq j i x hx,qq j i x hx⟩,fun x hx => by
        have he := (hx i).2
        unfold changeQ at he;grind⟩
  exact hz.result hp pz u hu

end ClockSpectra.EqualAffine.Relation.Derivative
