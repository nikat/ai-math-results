import MSSC.Primes

/-!
A near-linear search interval for K distinct prime moduli. The proof
uses the common-multiple estimate from MSSC.Primes with an exponent
chosen to match the bit length of the search interval.
-/

namespace MSSC.ExactFilter

def limit (K : Nat) : Nat := 64*K*(K.log2+1)

def primes (K : Nat) : List Nat := (Filter.primesThrough (limit K)).take K

theorem limit_le {K L : Nat} (h : K < 2^L) : limit K ≤ 64*K*(L+1) := by
  by_cases hz : K = 0
  · simp [limit, hz]
  · exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.le_of_lt ((Nat.log2_lt hz).mpr h)))

private theorem count (K : Nat) : K ≤ (Filter.primesThrough (limit K)).length := by
  by_cases hK : K = 0
  · simp [hK]
  let D := K.log2 + 1
  have pos : 0 < D := Nat.succ_pos _
  have size : limit K ≤ 2^(8*D) := by
    calc
      limit K ≤ 2^6 * 2^D * 2^D :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_log2_self))
          (Nat.le_of_lt Nat.lt_two_pow_self)
      _ = 2^(6+D+D) := by rw [← Nat.pow_add, ← Nat.pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have room : 2*(8*D*K)+1 ≤ limit K := by
    have h := Nat.mul_pos pos (Nat.pos_of_ne_zero hK)
    change 2*(8*D*K)+1 ≤ 64*K*D
    rw [Nat.mul_right_comm 64, Nat.mul_assoc 64, Nat.mul_assoc 8]
    omega
  have enough : 2^(8*D*K) ≤ 2^(8*D*(Filter.primesThrough (limit K)).length) := by
    rw [Nat.pow_mul 2 (8*D) (Filter.primesThrough (limit K)).length]
    exact Nat.le_trans (Filter.primeCountLower room) (Nat.pow_le_pow_left size _)
  exact Nat.le_of_mul_le_mul_left ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp enough)
    (Nat.mul_pos (by decide) pos)

theorem supply (K : Nat) :
    (primes K).length = K ∧ (primes K).Nodup ∧
    ∀ q ∈ primes K, Filter.PrimeModulus q ∧ q ≤ limit K := by
  refine ⟨?_, (List.take_sublist _ _).nodup (Filter.primesThrough_nodup _), ?_⟩
  · exact (List.length_take ..).trans (Nat.min_eq_left (count K))
  · intro q hq
    exact (Filter.mem_primesThrough.mp (List.mem_of_mem_take hq)).symm

end MSSC.ExactFilter
