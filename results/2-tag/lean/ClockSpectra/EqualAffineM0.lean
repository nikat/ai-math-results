import ClockSpectra.EqualAffineActions
namespace ClockSpectra.EqualAffine.Relation
variable {P : Rules} {d : Inverse P}

theorem Reach.tau (d : Inverse P) (i : Int) : Reach d (Relation.tau d i) := by
  have h₁ : Reach d (Relation.tau d 1) := by
    have he : Reach d (Relation.inv (Relation.r d) * Relation.s d) := .mul (.inv .r) .s
    rw [← rs,left_cancel] at he;exact he
  have hn (n : Nat) : Reach d (Relation.tau d n) := by
    induction n with
    | zero => rw [Int.natCast_zero,tau_zero];exact .one
    | succ n ih => rw [Int.natCast_add_one,← tau_add];exact .mul ih h₁
  by_cases hi : 0 ≤ i
  · rw [← Int.toNat_of_nonneg hi];exact hn _
  · have he := Reach.inv (hn (-i).toNat)
    rw [tau_inv,Int.toNat_of_nonneg (by omega : 0 ≤ -i),Int.neg_neg] at he;exact he

theorem Reach.conjugate {a b : Q d} (ha : Reach d a) (hb : Reach d b) :
    Reach d (conj a b) := .mul (.mul ha hb) (.inv ha)

theorem Reach.p_mem (d : Inverse P) (i : Int) : Reach d (p d i) :=
  (Reach.tau d i).conjugate (.mul .r .r)

theorem Reach.q_mem (d : Inverse P) (i : Int) : Reach d (q d i) :=
  (Reach.tau d i).conjugate (.mul .s .s)

theorem M0.seed_mem (d : Inverse P) : M0 d (seed d) := by
  simpa using M0.basic 1 (Reach.one (d := d))

theorem M0.sub {v w : Vect d} (hv : M0 d v) (hw : M0 d w) : M0 d (v-w) := .add hv (.neg hw)

theorem M0.act {a : Q d} {v : Vect d} (ha : Reach d a) (hv : M0 d v) :
    M0 d (applyQ a v) := by
  induction hv with
  | zero => rw [apply_zero];exact .zero
  | basic b hb => rw [← apply_mul];exact .basic _ (.mul ha hb)
  | add _ _ ih jh => rw [apply_add];exact .add ih jh
  | neg _ ih => rw [apply_neg];exact .neg ih

theorem M0.change {a : Q d} {v : Vect d} (ha : Reach d a) (hv : M0 d v) :
    M0 d (changeQ a v) := .sub (M0.act ha hv) hv

end ClockSpectra.EqualAffine.Relation
