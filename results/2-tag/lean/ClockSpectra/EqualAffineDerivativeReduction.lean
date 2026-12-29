import ClockSpectra.EqualAffineDerivativeOperators

/-! The derivative identity on every even translate. Only products
of two first differences on the doubled orbit are used. -/
namespace ClockSpectra.EqualAffine.Relation.Derivative
open Word Same
variable {P : Rules} {d : Inverse P} {i : Int} {v : Vect d}

def rowE (d : Inverse P) (u : Int) := applyQ (tau d u) (seed d)
def rowF (d : Inverse P) (u : Int) := applyQ (tau d u) (applyQ (r d) (seed d))
def eta (d : Inverse P) (u : Int) := rowE d u + rowF d (u+1)
def pair (d : Inverse P) (u : Int) := rowE d u + rowF d u
def both (d : Inverse P) := pair d 0 + pair d 1

theorem pair_omega (d : Inverse P) (u : Int) :
    pair d u=applyQ (tau d u) (omegaV d) := by rw [omegaV,apply_add];rfl

theorem eta_mem (d : Inverse P) (u : Int) : M0 d (eta d u) :=
  .add (.basic _ (Reach.tau _ _)) (.act (Reach.tau _ _) (.basic _ .r))
theorem omega_mem (d : Inverse P) : M0 d (omegaV d) :=
  .add (M0.seed_mem d) (.basic _ .r)
theorem both_mem (d : Inverse P) : M0 d (both d) := by
  rw [both,pair_omega,pair_omega]
  exact .add (.act (Reach.tau _ _) (omega_mem d)) (.act (Reach.tau _ _) (omega_mem d))

theorem b_reach (d : Inverse P) : Reach d (b d) := .mul .r (.inv (Reach.tau _ _))

theorem side_mem (d : Inverse P) (i : Int) (a : Bool) : M0 d (Dv d (side P i a)) := by
  rw [D_side]
  exact M0.act (Reach.tau _ _) (.add (M0.seed_mem _) (.basic _ (b_reach _)))

theorem C_mem (d : Inverse P) : M0 d (Dv d (C P)) := by
  rw [D_C]
  exact .add (omega_mem _) (.act (.mul .r .r)
    (.add (.act (b_reach _) (omega_mem _))
      (.sub (M0.seed_mem _) (.basic _ ((b_reach _).conjugate (.mul .r .r))))))

theorem SquareZero.side_small (h : SquareZero d) (i : Int) (a : Bool) :
    Small (Dv d (side P i a)-eta d (2*i)) := by
  rw [D_side,apply_add,←apply_mul,translate_b,apply_mul,apply_mul,
    eta,rowE,rowF]
  have he := (h.tip (2*i)).small _ (show M0 d (rowF d (2*i+1)) from
    .act (Reach.tau _ _) (.basic _ .r))
  unfold rowF at he
  rw [show ∀ a b c : Vect d, a+b-(a+c)=b-c by intros;grind]
  exact he

theorem SquareZero.C_small (h : SquareZero d) :
    Small (Dv d (C P)-both d) := by
  let X := applyQ (b d) (omegaV d)
  let Y := changeQ (conj (b d) (r d*r d)) (seed d)
  have hb : First (conj (b d) (r d*r d)) := by
    rw [b_conj]
    exact (h.tip 0).conjugate (h.fp 1)
  have hm : M0 d (X-Y) :=
    .sub (.act (b_reach _) (omega_mem _)) (.change hb.reach (M0.seed_mem _))
  have he : Small (X-applyQ (tau d 1) (omegaV d)) := by
    have ha := (h.tip 0).small _ (show M0 d (applyQ (tau d 1) (applyQ (r d) (omegaV d)))
      from .act (Reach.tau _ _) (.act .r (omega_mem d)))
    have hs : Small (applyQ (tau d 1) (applyQ (r d) (omegaV d))-
        applyQ (tau d 1) (omegaV d)) := by
      rw [←apply_sub,show applyQ (r d) (omegaV d)-omegaV d =
            changeQ (r d*r d) (seed d) by rw [omegaV,apply_add,changeQ,apply_mul];grind,
          apply_change]
      exact (h.fp 1).small _ (.basic _ (Reach.tau _ _))
    unfold X
    rw [b_fact,apply_mul,apply_mul]
    have hk := ha.add hs
    rw [changeQ,show ∀ a b c : Vect d, a-b+(b-c)=a-c by intros;grind] at hk
    exact hk
  have ht := (h.fp 0).small _ hm
  rw [p_zero] at ht
  have hk := (ht.add he).sub (hb.small _ (M0.seed_mem d))
  rw [D_C,both,pair_omega,pair_omega,tau_zero,apply_one]
  change Small (omegaV d+applyQ _ (X+(seed d-_))-(omegaV d+_))
  rw [show seed d-applyQ (conj (b d) (r d*r d)) (seed d)= -Y by
        unfold Y changeQ;grind]
  change Small (changeQ (r d*r d) (X-Y)+(X-applyQ (tau d 1) (omegaV d))-Y) at hk
  rw [changeQ,show ∀ a b c e : Vect d, a-(b-c)+(b-e)-c=a-e by intros;grind] at hk
  rw [show ∀ a b c : Vect d, a+b-(a+c)=b-c by intros;grind]
  exact hk

end ClockSpectra.EqualAffine.Relation.Derivative
