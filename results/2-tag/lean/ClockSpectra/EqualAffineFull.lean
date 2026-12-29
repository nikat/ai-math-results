import ClockSpectra.EqualAffineFields
import ClockSpectra.EqualAffineVectorFormula
import ClockSpectra.EqualAffineDerivativeEquation

/-! Synthesis of the integral module argument for the inverse case. -/
namespace ClockSpectra.EqualAffine.Relation
variable {P : Rules}

theorem shifted_q (d : Inverse P) (j : Int) :
    (sys d).Q (j+1) ((sys d).E 1+(sys d).F 1) =
      (sys d).L.act 2 ((sys d).Q j (sys d).omega) := by
  change changeQ (q d (j+1))
      (applyQ (tau d 1) (seed d) + applyQ (tau d 1) (applyQ (r d) (seed d))) =
    applyQ (l d 2) (changeQ (q d j)
      (applyQ (tau d 0) (seed d)+applyQ (tau d 0) (applyQ (r d) (seed d))))
  rw [tau_zero,apply_one,apply_one,← apply_add,show l d 2=tau d 1 by rw [tau,Int.mul_one],
    apply_change,q,q,← conj_cat,tau_add,Int.add_comm 1]

theorem full {n : Nat} (hn : Level P n) (hk : K P=0) (hc : common P=1) : HasClass P .II := by
  let d : Inverse P := ⟨hn.toLayout,hk,hn.diff⟩
  have hp : period P%2=0 := by
    have h₀ := (d.params hk).2
    have h₁ := hn.den
    have h₂ := hn.diff
    unfold K at hk
    omega
  have hpp (i j : Int) (v : Vect d) (_ : M0 d v) :
      changeQ (p d i) (changeQ (p d j) v)=0 := pp d (Reach.tau d i) (Reach.tau d j) v
  have hqq (i j : Int) (v : Vect d) (_ : M0 d v) :
      changeQ (q d i) (changeQ (q d j) v)=0 := qq d (Reach.tau d i) (Reach.tau d j) v
  have hpq (i j : Int) (v : Vect d) (hv : M0 d v) :
      changeQ (p d i) (changeQ (q d j) v)=0 :=
    (mixed (Reach.tau d i) (Reach.tau d j) hv).1
  have hqp (i j : Int) (v : Vect d) (hv : M0 d v) :
      changeQ (q d i) (changeQ (p d j) v)=0 :=
    (mixed (Reach.tau d j) (Reach.tau d i) hv).2
  apply ultimate d hn hc _ hpp hpq hqp hqq
  refine ⟨fun i => change_add (p d i),fun i => change_add (q d i),?_,pc d,qc d,shifted_q d,
    pvector d hpp hpq hqp hqq (pc d),qvector d hpp hpq hqp hqq (pc d),?_⟩
  · intro i
    change applyQ (l d i) (z d+z d) = z d+z d
    rw [apply_add,apply_z]
  · exact Derivative.equation d hp hpp hpq hqp hqq (fun i j => pc d j i)

end ClockSpectra.EqualAffine.Relation
