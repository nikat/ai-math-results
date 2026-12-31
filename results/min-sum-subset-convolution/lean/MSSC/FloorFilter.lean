import MSSC.ExactPrimes
import MSSC.Select

/-! A signed floor coordinate for mixed-block convolution. The prime and
multiplier are chosen in two separate uniform steps. The common denominator
in the proof is never stored in the comparison program. -/

namespace MSSC.FloorFilter
open Filter

def radix (l : Nat) := 8 * 2^l

def moduli (B p : Nat) := (ExactFilter.primes (B*p+p)).drop p

def upper (B p : Nat) := ExactFilter.limit (B*p+p)

theorem positive (l : Nat) : 0 < radix l :=
  Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

/-- The list omits the first p primes. Every retained modulus is at least
p, as witnessed by p distinct smaller natural numbers. -/
theorem supply (B p : Nat) :
    (moduli B p).length = B*p ∧ (moduli B p).Nodup ∧
      ∀ q ∈ moduli B p, PrimeModulus q ∧ p ≤ q ∧ q ≤ upper B p := by
  let xs := ExactFilter.primes (B*p+p)
  obtain ⟨len,nd,pr⟩ := ExactFilter.supply (B*p+p)
  change xs.length = _ at len
  have nd' : xs.Nodup := nd
  have lt : xs.Pairwise (· < ·) := (List.pairwise_lt_range.filter primeTest).take
  change (xs.drop p).length = _ ∧ (xs.drop p).Nodup ∧ _
  refine ⟨by rw [List.length_drop,len]; omega, (List.drop_sublist _ _).nodup nd', ?_⟩
  intro q hq
  have mem : q ∈ xs.drop p := hq
  obtain ⟨prime, hi⟩ := pr q (List.mem_of_mem_drop mem)
  refine ⟨prime,?_,hi⟩
  have cut : (xs.take p ++ xs.drop p).Pairwise (· < ·) := by
    rw [List.take_append_drop]
    exact lt
  have sub : xs.take p ⊆ List.range q :=
    fun i hi => List.mem_range.mpr ((List.pairwise_append.mp cut).2.2 i hi q mem)
  have t := ((List.take_sublist p xs).nodup nd').length_le_of_subset sub
  rw [List.length_take,len,List.length_range] at t
  omega

/-- There is no rejection of exact sums, including signed summands and
input zero. -/
theorem exact_sum {B l q a : Nat} {x y z : Int}
    (hq : q ∈ moduli B (radix l)) (h : x+y=z) :
    Pass (radix l) q a x y z := by
  have hp := positive l
  have hq' := ((supply B (radix l)).2.2 q hq).2.1
  exact noFalseNegative (by omega) (by omega) h

/-- The numerator weights each multiplier for q by D/q where D is the
product of all the moduli. Division by D times the number of moduli gives
the probability under uniform q followed by uniform a below q. -/
theorem average {B : Nat} (l : Nat) {x y z : Int} (nz : x+y-z ≠ 0)
    (small : (x+y-z).natAbs < 2^B) :
    let p := radix l
    let qs := moduli B p
    0 < qs.prod * qs.length ∧
    8 * (2^l * passMass p qs.prod x y z qs) ≤ 6 * (qs.prod * qs.length) := by
  let p := radix l
  obtain ⟨len,nd,h⟩ := supply B p
  have a := primeListBound (positive l) (fun q hq => (h q hq).2.1) nd
    (fun q hq => (h q hq).1) (Nat.le_of_eq len.symm) nz small
  simpa only [p,radix,Nat.mul_assoc] using a

theorem probability (n β l : Nat) {x y z : Int} (nz : x+y-z ≠ 0)
    (small : (x+y-z).natAbs < 2^(n+β+7)) :
    let qs := moduli (n+β+7) (radix l)
    0 < qs.prod * qs.length ∧
    2^l * passMass (radix l) qs.prod x y z qs ≤ qs.prod * qs.length := by
  obtain ⟨h,b⟩ := average l nz small
  exact ⟨h,by omega⟩

end MSSC.FloorFilter
