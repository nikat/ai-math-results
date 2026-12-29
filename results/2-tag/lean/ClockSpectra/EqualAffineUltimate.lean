import ClockSpectra.KModuleBalance
import ClockSpectra.EqualAffineM0
import ClockSpectra.EqualAffineEnd

/-!
# Periodic orbit of the relator module

The path starts in the span of the reachable conjugates of the seed.
All simultaneous nilpotence hypotheses are needed only on this span.
-/
namespace ClockSpectra.EqualAffine.Relation
open Lean.Grind KModule
variable {P : Rules} {n : Nat} {d : Inverse P}

def sys (d : Inverse P) : KModule.System (Vect d) where
  L := {
    act := fun i => applyQ (l d i)
    zero := fun x => by rw [l_zero,apply_one]
    cat := fun i j x => by rw [←apply_mul,l_add]
    add := fun i => apply_add (l d i) }
  P := fun i => changeQ (p d i)
  Q := fun i => changeQ (q d i)
  E := fun i => applyQ (tau d i) (seed d)
  F := fun i => applyQ (tau d i) (applyQ (r d) (seed d))
  z := z d + z d

def cycle (d : Inverse P) : Q d := conj (r d) (tau d 1)

theorem cycle_reach (d : Inverse P) : Reach d (cycle d) :=
  Reach.mul (.mul .r (Reach.tau d 1)) (.inv .r)

theorem cycle_iter (d : Inverse P) (v : Vect d) (m : Nat) :
    iter (applyQ (cycle d)) v m = applyQ (conj (r d) (tau d m)) v := by
  induction m with
  | zero =>
    rw [iter,Int.natCast_zero,tau_zero,conj,one_right,cancel_right,apply_one]
  | succ m ih =>
    rw [iter,ih,←apply_mul,cycle,←conj_mul,tau_add,Int.natCast_add_one,Int.add_comm 1]

theorem central_tau (d : Inverse P) : centerQ (tau d (period P).natAbs) := by
  apply central_mul d
  have he : period P ∣ ((period P).natAbs : Int) := Int.dvd_natAbs.mpr (Int.dvd_refl _)
  exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right he)

theorem cycle_periodic (d : Inverse P) (v : Vect d) :
    iter (applyQ (cycle d)) v (period P).natAbs = v := by
  have ht : conj (r d) (tau d (period P).natAbs) = tau d (period P).natAbs :=
    commutes.mpr (commutes.mp (central_tau d (r d))).symm
  rw [cycle_iter,ht]
  exact Vect.ext (central_tau d v.val)

theorem cycle_eq (d : Inverse P) : cycle d =
    q d 0 * tau d (-1) * inv (p d 0) := by
  rw [q_zero,p_zero,←tau_inv,←rs]
  unfold cycle conj
  rw [m_assoc (_*_) (r d * tau d 1),m_assoc (r d) (tau d 1) (inv (tau d 1)),cancel_right,one_right,
    inv_cat,m_assoc (r d * tau d 1),right_cancel]

theorem change_inverse (a : Q d) (v : Vect d) (h : changeQ a (changeQ a v) = 0) :
    applyQ (inv a) v = v - changeQ a v := by
  have he : applyQ a (v-changeQ a v) = v := by
    rw [apply_sub]
    unfold changeQ at h ⊢
    grind
  exact (congrArg (applyQ (inv a)) he.symm).trans (apply_cancel' _ _)

theorem orbit (d : Inverse P)
    (pp : ∀ i j v, M0 d v → changeQ (p d i) (changeQ (p d j) v) = 0)
    (pq : ∀ i j v, M0 d v → changeQ (p d i) (changeQ (q d j) v) = 0)
    (qp : ∀ i j v, M0 d v → changeQ (q d i) (changeQ (p d j) v) = 0)
    (qq : ∀ i j v, M0 d v → changeQ (q d i) (changeQ (q d j) v) = 0) :
    (sys d).Orbit (applyQ (cycle d)) (period P).natAbs (M0 d) where
  initial := by
    have he := M0.seed_mem d
    simp only [sys,KModule.System.omega,tau_zero,apply_one]
    exact he.add (.basic _ .r)
  stable := fun _ hv => M0.act (cycle_reach d) hv
  shift := fun _ m hv => M0.act (Reach.tau d m) hv
  pow := cycle_periodic d
  period := fun v => Vect.ext (central_tau d v.val)
  tauE := by
    intro i
    change applyQ (tau d (i+_)) _ = _
    rw [←tau_add,apply_mul,show applyQ (tau d (period P).natAbs) (seed d) = seed d from
      Vect.ext (central_tau d _)]
    rfl
  Bstep := by
    intro v hv
    rw [cycle_eq,apply_mul,apply_mul,change_inverse _ _ (pp 0 0 _ hv)]
    let w := applyQ (tau d (-1)) (v-changeQ (p d 0) v)
    change applyQ (q d 0) w = w + changeQ (q d 0) w
    unfold changeQ
    grind
  tauP := by
    intro j v
    change applyQ (tau d j) (changeQ (p d 0) v) = _
    rw [apply_change,p_zero]
    rfl
  tauQ := by
    intro j v
    change applyQ (tau d j) (changeQ (q d 0) v) = _
    rw [apply_change,q_zero]
    rfl
  pp := pp
  pq := pq
  qp := qp
  qq := qq

theorem powers_val (v : Vect d) (m : Nat) :
    (((m:Int) • v : Vect d)).val = qpow v.val m := by
  change (Vect.scaleZ (m:Int) v).val = _
  rw [Vect.scale_nat]
  induction m with
  | zero => rfl
  | succ m ih =>
    change (Vect.scale m v + v).val = _
    rw [Vect.val_add,ih,qpow]

theorem ultimate (d : Inverse P) (hn : Level P n) (hc : common P = 1) (h : (sys d).Laws)
    (pp : ∀ i j v, M0 d v → changeQ (p d i) (changeQ (p d j) v) = 0)
    (pq : ∀ i j v, M0 d v → changeQ (p d i) (changeQ (q d j) v) = 0)
    (qp : ∀ i j v, M0 d v → changeQ (q d i) (changeQ (p d j) v) = 0)
    (qq : ∀ i j v, M0 d v → changeQ (q d i) (changeQ (q d j) v) = 0) :
    HasClass P .II := by
  have he := (orbit d pp pq qp qq).torsion h
  change (8*((period P).natAbs : Int)) • (z d + z d) = 0 at he
  have ht : (((16*(period P).natAbs : Nat) : Int) • z d : Vect d) = 0 := by
    rw [show ((16*(period P).natAbs : Nat) : Int) =
      8*((period P).natAbs : Int) + 8*((period P).natAbs : Int) by omega,
        IntModule.add_zsmul]
    rwa [IntModule.zsmul_add] at he
  apply finish d hn hc
  have hh := congrArg Vect.val ht
  rwa [powers_val,val_z,Vect.val_zero] at hh

end ClockSpectra.EqualAffine.Relation

