import MSSC.Primes

/-! Exact modular tests refine by multiplying the current modulus.
A false positive forces the new prime to divide the residual. -/
namespace MSSC.ExactFilter

def hit (Q : Nat) (r : Int) : Bool := decide (Q ∣ r.natAbs)

theorem hit_iff (Q : Nat) (x y z : Int) :
    hit Q (x+y-z) = true ↔ (x+y) % (Q:Int) = z % (Q:Int) := by
  rw [hit, decide_eq_true_eq, ← Int.natCast_dvd_natCast, Int.dvd_natAbs,
    Int.dvd_iff_emod_eq_zero, Int.emod_eq_emod_iff_emod_sub_eq_zero]

theorem refine_hit {Q q : Nat} {r : Int} (h : hit (Q*q) r = true) : hit Q r = true :=
  decide_eq_true (Nat.dvd_trans (Nat.dvd_mul_right Q q) (of_decide_eq_true h))

private theorem prime_pairs {qs : List Nat} (nd : qs.Nodup)
    (hp : ∀ q ∈ qs, Filter.PrimeModulus q) : qs.Pairwise Nat.Coprime := by
  refine List.Pairwise.imp_of_mem ?_ nd
  intro a b ha hb ne
  rcases (hp a ha).2 _ (Nat.gcd_dvd_left a b) with left | left
  · exact left
  rcases (hp b hb).2 _ (Nat.gcd_dvd_right a b) with right | right
  · exact right
  exact False.elim (ne (left.symm.trans right))

theorem few {r : Int} {B : Nat} {qs : List Nat} (Q : Nat)
    (nz : r ≠ 0) (small : r.natAbs < 2^B) (nd : qs.Nodup)
    (hp : ∀ q ∈ qs, Filter.PrimeModulus q) :
    (qs.filter (fun q => hit (Q*q) r)).length ≤ B := by
  have bad := Filter.fewExceptions (by omega) small (prime_pairs nd hp)
  apply Nat.le_trans _ (Nat.le_of_lt bad)
  apply (List.filter_sublist.nodup nd).length_le_of_subset
  intro q hq
  obtain ⟨mem,pass⟩ := List.mem_filter.mp hq
  have div : q ∣ r.natAbs := Nat.dvd_trans (Nat.dvd_mul_left q Q) (of_decide_eq_true pass)
  apply List.mem_filter.mpr
  refine ⟨mem, decide_eq_true ?_⟩
  rw [Nat.gcd_eq_left div]
  have := (hp q mem).1
  omega

end MSSC.ExactFilter
