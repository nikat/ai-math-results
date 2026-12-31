import MSSC.ExactPrimes
import MSSC.ExactDivides
import MSSC.JointStage

/-! Averaging a weighted list of residuals over one prime refinement. -/
namespace MSSC.ExactFilter
open Select

def keep (Q : Nat) (e : Event) : Bool := hit Q (e.x+e.y-e.z)

def value (Q : Nat) (xs : List Event) := total (xs.filter (keep Q))

private theorem sum_cons (Q : Nat) (qs : List Nat) (e : Event) (xs : List Event) :
    (qs.map fun q => value (Q*q) (e::xs)).sum =
      (qs.filter fun q => keep (Q*q) e).length * e.weight +
      (qs.map fun q => value (Q*q) xs).sum := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.filter_cons]
    cases pass : keep (Q*q) e <;>
      simp only [pass, Bool.false_eq_true, ite_false, ite_true, List.length_cons,
        Nat.succ_mul, value, total, List.filter_cons, List.map_cons, List.sum_cons] <;> omega

private theorem sum_bound {B : Nat} (Q : Nat) (qs : List Nat)
    (nd : qs.Nodup) (hp : ∀ q ∈ qs, Filter.PrimeModulus q)
    (xs : List Event) (small : ∀ e ∈ xs, Small B e) :
    (qs.map fun q => value (Q*q) xs).sum ≤ B * value Q xs := by
  induction xs with
  | nil => simp [value, total, List.map_const', List.sum_replicate_nat]
  | cons e xs ih =>
    have tail := ih (fun a ha => small a (List.mem_cons_of_mem _ ha))
    rw [sum_cons]
    by_cases pass : keep Q e = true
    · obtain ⟨nz,bd⟩ := small e List.mem_cons_self
      have h : value Q (e::xs) = e.weight + value Q xs := by
        simp [value, total, pass]
      rw [h, Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (few Q nz bd nd hp)) tail
    · have none : (qs.filter fun q => keep (Q*q) e) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro q _ h
        exact pass (refine_hit h)
      have h : value Q (e::xs) = value Q xs := by simp [value, pass]
      rw [none, List.length_nil, Nat.zero_mul, Nat.zero_add, h]
      exact tail

private theorem sum_lower (qs : List Nat) (f : Nat → Nat) (u r : Nat)
    (h : ∀ q ∈ qs, r < u * f q) : qs.length * (r+1) ≤ u * (qs.map f).sum := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm, List.map_cons, List.sum_cons, Nat.mul_add u]
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem average {B u : Nat} (Q : Nat) (hb : 0 < B) (hu : 0 < u)
    (xs : List Event) (small : ∀ e ∈ xs, Small B e) :
    ∃ q, (0 < q ∧ q ≤ limit (B*u)) ∧ u * value (Q*q) xs ≤ value Q xs := by
  obtain ⟨len, nd, spec⟩ := supply (B*u)
  have upper := sum_bound Q _ nd (fun q hq => (spec q hq).1) xs small
  apply Classical.byContradiction
  intro no
  have lower := sum_lower (primes (B*u)) (fun q => value (Q*q) xs) u (value Q xs) (by
    intro q hq
    obtain ⟨⟨two,_⟩,bound⟩ := spec q hq
    exact Nat.lt_of_not_ge fun le => no ⟨q,⟨by omega,bound⟩,le⟩)
  rw [len] at lower
  have h := Nat.le_trans lower (Nat.mul_le_mul_left u upper)
  rw [← Nat.mul_assoc, Nat.mul_comm u B] at h
  exact Nat.not_lt_of_ge h (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.mul_pos hb hu))

/-- Equalities pass every modulus and add the same weight to all scores. -/
theorem value_offset (D : Nat) (ps : List Joint.Pool) :
    ∃ k : Nat, ∀ Q, value Q (Joint.flatten D ps) =
      value Q (Joint.flatten D (Joint.redact ps)) + k := by
  let xs := Joint.flatten D ps
  let equalities := xs.filter fun e => !Joint.bad e
  refine ⟨total equalities, ?_⟩
  intro Q
  have pass : equalities.filter (keep Q) = equalities := by
    apply List.filter_eq_self.mpr
    intro e he
    have hz := (List.mem_filter.mp he).2
    simp [Joint.bad] at hz
    simp [keep, hit, hz]
  have balance :=
    (((List.filter_append_perm Joint.bad xs).filter (keep Q)).map Event.weight).sum_nat
  rw [List.filter_append, pass, List.map_append, List.sum_append] at balance
  rw [Joint.flatten_redact]
  exact balance.symm

end MSSC.ExactFilter
