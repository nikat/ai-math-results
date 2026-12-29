import ClockSpectra.EqualAffineDerivative
import ClockSpectra.EqualAffineVectors
import ClockSpectra.EqualAffineCentral

/-! The derivative as a crossed homomorphism with values in the
additive span of the conjugates of the square. -/
namespace ClockSpectra.EqualAffine.Relation
open Word Same
namespace Derivative
variable {P : Rules} {d : Inverse P}

def L (d : Inverse P) (w : Word) := image d (up P w)

theorem deriv_span (d : Inverse P) (w : Word) : Span d (image d (deriv P w)) := by
  induction w with
  | h => rw [deriv_h];exact (e d).2
  | hi => rw [deriv_hi];exact ((Span.neg (e d).2).act _)
  | t i => rw [deriv_t];exact .zero
  | cat u v ih jh => exact .mul ih (jh.act (image d (up P u)))

def raw (d : Inverse P) (w : Word) : Vect d := ⟨_,deriv_span d w⟩
def Dv (d : Inverse P) (w : Word) : Vect d := raw d w+raw d w

theorem L_cat (d : Inverse P) (u v : Word) : L d (u*v)=L d u*L d v := rfl
theorem L_rev (d : Inverse P) (u : Word) : L d (rev u)=inv (L d u) := by
  rw [L,up_rev,image_inv];rfl
theorem L_ad (d : Inverse P) (u v : Word) :
    L d (ad u v)=conj (L d u) (L d v) := by rw [L,up_ad,image_ad];rfl

theorem back (a : Q d) (v : Vect d) : applyQ (inv a) (applyQ a v)=v := by
  rw [←apply_mul,cancel_left,apply_one]
theorem forth (a : Q d) (v : Vect d) : applyQ a (applyQ (inv a) v)=v := by
  rw [←apply_mul,cancel_right,apply_one]
theorem nil (a : Q d) : applyQ a 0=0 := by
  apply Vect.ext
  simp [conj]

theorem D_h (d : Inverse P) : Dv d h=e d+e d := by
  rw [Dv,show raw d h=e d from Vect.ext (deriv_h d)]
theorem D_hi (d : Inverse P) : Dv d hi= -applyQ (inv (L d h)) (e d+e d) := by
  have h₁ : raw d hi= -applyQ (inv (L d h)) (e d) := by
    apply Vect.ext
    change image d (deriv P hi)=inv (conj (inv (rotation d)) (E d))
    rw [deriv_hi,conj_inv]
  rw [Dv,h₁,apply_add];grind
theorem D_t (d : Inverse P) (i : Int) : Dv d (t i)=0 := by
  rw [Dv,show raw d (t i)=0 from rfl];grind
theorem D_cat (d : Inverse P) (u v : Word) :
    Dv d (u*v)=Dv d u+applyQ (L d u) (Dv d v) := by
  simp only [Dv,apply_add,show raw d (u*v)=raw d u+applyQ (L d u) (raw d v) from rfl]
  grind

theorem D_rev (d : Inverse P) (w : Word) :
    Dv d (rev w)= -applyQ (inv (L d w)) (Dv d w) := by
  induction w with
  | h => rw [rev,D_hi,D_h]
  | hi =>
    change Dv d h= -applyQ (inv (L d (rev h))) (Dv d hi)
    rw [D_hi,D_h,L_rev,inv_inv,apply_neg,forth];grind
  | t i => rw [rev,D_t,D_t,nil];grind
  | cat u v ih jh =>
    rw [rev,D_cat,←show u*v=cat u v from rfl,D_cat,ih,jh,L_rev,L_cat,
      inv_cat,apply_mul,apply_add,back,apply_add,apply_neg]
    grind

theorem D_ad (d : Inverse P) (u v : Word) :
    Dv d (ad u v)=applyQ (L d u) (Dv d v) +
      (Dv d u-applyQ (L d (ad u v)) (Dv d u)) := by
  rw [ad,D_cat,D_cat,D_rev,L_cat,L_cat,L_cat,L_rev]
  simp only [apply_mul,apply_neg]
  grind

theorem D_comm (d : Inverse P) (u v : Word) :
    Dv d (comm u v)=applyQ (L d u) (Dv d v) +
      (Dv d u-applyQ (conj (L d u) (L d v)) (Dv d u)) -
      applyQ (conj (L d u) (L d v)) (applyQ (inv (L d v)) (Dv d v)) := by
  rw [comm,D_cat,D_ad,D_rev,L_ad,apply_neg];grind

end Derivative
end ClockSpectra.EqualAffine.Relation
