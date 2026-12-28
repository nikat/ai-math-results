import MSSC.Filter

/-!
Prime supply for the signed modular filter. The argument compares two
bounds for a common multiple of 1 through N. The lower bound uses
integer finite differences, so it needs no estimates for factorials
or valuations. All logarithmic estimates are replaced by power bounds.
-/
namespace MSSC.Filter

/-- Test all possible divisors. This is deliberately elementary. -/
def primeTest (q : Nat) : Bool :=
  decide (2 ≤ q) &&
  (List.range (q+1)).all fun d => decide (d ∣ q → d = 1 ∨ d = q)

theorem primeTest_iff (q : Nat) : primeTest q = true ↔ PrimeModulus q := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, PrimeModulus]
  constructor
  · rintro ⟨hq, h⟩
    refine ⟨hq, ?_⟩
    intro d hd
    exact h d (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hd)) hd
  · rintro ⟨hq, h⟩
    exact ⟨hq, fun d _ => h d⟩

def primesThrough (N : Nat) := (List.range (N+1)).filter primeTest

theorem mem_primesThrough {N q : Nat} :
    q ∈ primesThrough N ↔ q ≤ N ∧ PrimeModulus q := by
  simp only [primesThrough, List.mem_filter, List.mem_range, Nat.lt_succ_iff, primeTest_iff]

theorem primesThrough_nodup (N : Nat) : (primesThrough N).Nodup :=
  List.filter_sublist.nodup List.nodup_range

/-- Product of the n consecutive positive integers immediately after a. -/
private def rise (a : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => rise a n * (a+n+1)

private theorem rise_succ (a n : Nat) : rise a (n+1) = rise a n * (a+n+1) := rfl

private theorem rise_pos (a n : Nat) : 0 < rise a n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos ih (Nat.succ_pos _)

private theorem rise_shift (a n : Nat) : (a+1) * rise (a+1) n = rise a (n+1) := by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    rw [rise_succ (a+1) n, ← Nat.mul_assoc, ih, rise_succ a (n+1)]
    rw [show a+1+n+1 = a+(n+1)+1 by omega]

/-- Multiply the two adjacent induction hypotheses by the missing
endpoint on each side. Taking the difference introduces a factor n+1. -/
private theorem rise_dvd {M N : Nat} (common : ∀ k, 0 < k → k ≤ N → k ∣ M)
    (a n : Nat) (bound : a+n+1 ≤ N) : rise a (n+1) ∣ M * rise 0 n := by
  induction n generalizing a with
  | zero =>
    have h := common (a+1) (by omega) (by omega)
    simpa [rise] using h
  | succ n ih =>
    have left := Nat.mul_dvd_mul_right (ih a (by omega)) (a+n+2)
    have right := Nat.mul_dvd_mul_left (a+1) (ih (a+1) (by omega))
    rw [rise_shift] at right
    change rise a (n+2) ∣ M * rise 0 n * (a+n+2) at left
    rw [Nat.mul_comm (a+1) (M * rise 0 n)] at right
    have h := Nat.dvd_sub left right
    rw [← Nat.mul_sub, show a+n+2-(a+1) = n+1 by omega] at h
    rw [rise_succ 0 n, Nat.zero_add, ← Nat.mul_assoc]
    exact h

private theorem rise_lower (a n : Nat) (ha : n ≤ a) :
    2^n * rise 0 n ≤ rise a (n+1) := by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    have h := Nat.mul_le_mul (ih (by omega)) (show 2*(n+1) ≤ a+(n+1)+1 by omega)
    rw [Nat.pow_succ, rise_succ 0 n, Nat.zero_add, rise_succ a (n+1)]
    grind

/-- Any positive common multiple of 1,...,2n+1 is at least 2^n. -/
theorem commonMultipleLower {M N n : Nat} (hM : 0 < M)
    (common : ∀ k, 0 < k → k ≤ N → k ∣ M) (bound : 2*n+1 ≤ N) :
    2^n ≤ M := by
  have hd := rise_dvd common n n (by omega)
  have h := Nat.le_of_dvd (Nat.mul_pos hM (rise_pos 0 n)) hd
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans (rise_lower n n (Nat.le_refl n)) h)
    (rise_pos 0 n)

private theorem primeFactor (m : Nat) (hm : 2 ≤ m) :
    ∃ p, PrimeModulus p ∧ p ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases prime : PrimeModulus m
    · exact ⟨m, prime, Nat.dvd_refl m⟩
    · have h : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
        apply Classical.byContradiction
        intro hn
        apply prime
        refine ⟨hm, ?_⟩
        intro d hd
        by_cases h₁ : d = 1
        · exact Or.inl h₁
        · right
          exact Decidable.byContradiction fun hₘ => hn ⟨d, hd, h₁, hₘ⟩
      obtain ⟨d, hd, h₁, hₘ⟩ := h
      have pos := Nat.pos_of_dvd_of_pos hd (by omega)
      have ub := Nat.le_of_dvd (by omega) hd
      obtain ⟨p, hp, hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p, hp, Nat.dvd_trans hpd hd⟩

private theorem largest (P : Nat → Prop) (hzero : P 0) (n : Nat) :
    ∃ e, P e ∧ ∀ j ≤ n, P j → j ≤ e := by
  induction n with
  | zero => exact ⟨0, hzero, fun _ hj _ => hj⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨n+1, h, fun _ hj _ => hj⟩
    · obtain ⟨e, he, best⟩ := ih
      refine ⟨e, he, ?_⟩
      intro j hj hj'
      have ne : j ≠ n+1 := fun heq => h (heq ▸ hj')
      exact best j (by omega) hj'

private theorem exponent_le {p j N : Nat} (hp : 2 ≤ p) (h : p^j ≤ N) : j ≤ N :=
  Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_trans (Nat.pow_le_pow_left hp j) h)

/-- A product of at most one power per prime, each at most N, suffices
to include every prime power up to N as a divisor. -/
private theorem collectPowers {N : Nat} (pos : 0 < N) (qs : List Nat) :
    ∃ M, 0 < M ∧ M ≤ N^qs.length ∧
      ∀ p ∈ qs, 2 ≤ p → ∀ j : Nat, p^j ≤ N → p^j ∣ M := by
  induction qs with
  | nil => exact ⟨1, Nat.zero_lt_one, by simp, by simp⟩
  | cons q qs ih =>
    obtain ⟨e, he, best⟩ := largest (fun e => 0 < q^e ∧ q^e ≤ N) (by simp; omega) N
    obtain ⟨M, hM, ub, powers⟩ := ih
    refine ⟨M * q^e, Nat.mul_pos hM he.1, ?_, ?_⟩
    · rw [List.length_cons, Nat.pow_succ]
      exact Nat.mul_le_mul ub he.2
    · intro p hp hl j hj
      rcases List.mem_cons.mp hp with h|h
      · subst p
        have le := best j (exponent_le hl hj) ⟨Nat.pow_pos (by omega), hj⟩
        exact Nat.dvd_trans (Nat.pow_dvd_pow q le) (Nat.dvd_mul_left ..)
      · exact Nat.dvd_trans (powers p h hl j hj) (Nat.dvd_mul_right ..)

/-- Repeatedly remove the highest power of a prime dividing m.
The cofactor is coprime to this power. -/
private theorem allDivisors {N M : Nat}
    (powers : ∀ p, PrimeModulus p → ∀ j : Nat, p^j ≤ N → p^j ∣ M)
    (m : Nat) (pos : 0 < m) (le : m ≤ N) : m ∣ M := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases small : m = 1
    · simp [small]
    obtain ⟨p, hp, hpm⟩ := primeFactor m (by omega)
    have h₂ := hp.1
    obtain ⟨e, he, best⟩ := largest (fun i => p^i ∣ m) (by simp) m
    have he₁ := best 1 (by omega) (by simpa using hpm)
    have hpow := powers p hp e (Nat.le_trans (Nat.le_of_dvd pos he) le)
    obtain ⟨r, hr⟩ := he
    have hrpos : 0 < r := Nat.pos_of_dvd_of_pos (hr ▸ Nat.dvd_mul_left r (p^e)) pos
    have hrlt : r < m := by
      have hlt : 1 < p^e := Nat.lt_of_lt_of_le (by omega : 1 < p)
        (Nat.le_self_pow (by omega : e ≠ 0) p)
      have hmul := Nat.mul_lt_mul_of_pos_right hlt hrpos
      omega
    have hn : ¬p ∣ r := by
      intro hpr
      have hdiv : p^(e+1) ∣ m := by
        rw [hr, Nat.pow_succ]
        exact Nat.mul_dvd_mul_left _ hpr
      have := best (e+1) (exponent_le h₂ (Nat.le_of_dvd pos hdiv)) hdiv
      omega
    have cop : Nat.Coprime p r := by
      rcases hp.2 _ (Nat.gcd_dvd_left p r) with h|h
      · exact h
      · have hd := Nat.gcd_dvd_right p r
        rw [h] at hd
        exact False.elim (hn hd)
    rw [hr]
    exact (cop.pow_left e).mul_dvd_of_dvd_of_dvd hpow
      (ih r hrlt hrpos (Nat.le_trans (Nat.le_of_lt hrlt) le))

theorem commonMultipleUpper {N : Nat} (pos : 0 < N) :
    ∃ M, 0 < M ∧ M ≤ N^(primesThrough N).length ∧ ∀ k, 0 < k → k ≤ N → k ∣ M := by
  obtain ⟨M, hM, ub, powers⟩ := collectPowers pos (primesThrough N)
  refine ⟨M, hM, ub, allDivisors ?_⟩
  intro p hp j le
  by_cases hj : j = 0
  · simp [hj]
  have h : p ≤ N := Nat.le_trans (Nat.le_self_pow hj p) le
  exact powers p (mem_primesThrough.mpr ⟨h, hp⟩) hp.1 j le

/-- An explicit Chebyshev-type bound, avoiding real logarithms. -/
theorem primeCountLower {n N : Nat} (bound : 2*n+1 ≤ N) :
    2^n ≤ N^(primesThrough N).length := by
  obtain ⟨M, hM, ub, common⟩ := commonMultipleUpper (N := N) (by omega)
  exact Nat.le_trans (commonMultipleLower hM common bound) ub

theorem polynomialPrimeCount (K : Nat) (pos : 0 < K) :
    2*K < (primesThrough (64*K^2)).length := by
  have square : 0 < K^2 := Nat.pow_pos pos
  have lb := primeCountLower (n := 16*K^2+1) (N := 64*K^2) (by omega)
  have size : 64*K^2 ≤ 2^(8*K) := by
    calc
      64*K^2 ≤ 2^6 * (2^K)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) 2)
      _ = 2^(6 + K*2) := by rw [Nat.pow_add, Nat.pow_mul]
      _ ≤ 2^(8*K) := Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.lt_of_not_ge
  intro small
  have ub : (64*K^2)^(primesThrough (64*K^2)).length ≤ 2^(16*K^2) := by
    calc
      _ ≤ (2^(8*K))^(2*K) :=
        Nat.le_trans (Nat.pow_le_pow_left size _) (Nat.pow_le_pow_right (Nat.two_pow_pos _) small)
      _ = 2^(16*K^2) := by
        rw [← Nat.pow_mul]
        congr 1
        rw [Nat.pow_two]
        grind
  have h := Nat.le_trans lb ub
  have bad := Nat.pow_lt_pow_right (a := 2) (by decide) (Nat.lt_succ_self (16*K^2))
  omega

private theorem splitAtLength (l : List Nat) (p : Nat) :
    (l.filter fun q => decide (q < p)).length +
    (l.filter fun q => decide (p ≤ q)).length = l.length := by
  induction l with
  | nil => simp
  | cons q l ih =>
    by_cases h : q < p
    · have hn : ¬p ≤ q := by omega
      simp only [List.filter_cons, decide_eq_true_eq, h, hn, ite_true, ite_false, List.length_cons]
      omega
    · have hn : p ≤ q := by omega
      simp only [List.filter_cons, decide_eq_true_eq, h, hn, ite_true, ite_false, List.length_cons]
      omega

/-- All primes in the closed interval [p, 64 (B p)^2]. -/
def primePool (p B : Nat) :=
  (primesThrough (64*(B*p)^2)).filter fun q => decide (p ≤ q)

theorem mem_primePool {p B q : Nat} :
    q ∈ primePool p B ↔ q ≤ 64*(B*p)^2 ∧ PrimeModulus q ∧ p ≤ q := by
  simp only [primePool, List.mem_filter, mem_primesThrough, decide_eq_true_eq, and_assoc]

theorem primePool_nodup (p B : Nat) : (primePool p B).Nodup :=
  List.filter_sublist.nodup (primesThrough_nodup _)

theorem primePool_length (p B : Nat) (hp : 0 < p) (hB : 0 < B) :
    B*p ≤ (primePool p B).length := by
  let l := primesThrough (64*(B*p)^2)
  have cnt : 2*(B*p) < l.length := polynomialPrimeCount (B*p) (Nat.mul_pos hB hp)
  have nd : (l.filter fun q => decide (q < p)).Nodup :=
    List.filter_sublist.nodup (primesThrough_nodup _)
  have sub : (l.filter fun q => decide (q < p)) ⊆ List.range p := by
    intro q hq
    exact List.mem_range.mpr (of_decide_eq_true (List.mem_filter.mp hq).2)
  have h := nd.length_le_of_subset sub
  rw [List.length_range] at h
  have hbp := Nat.mul_le_mul_right p (show 1 ≤ B by omega)
  have split := splitAtLength l p
  change B*p ≤ (l.filter fun q => decide (p ≤ q)).length
  omega

/-- The exact list used in one filter coordinate, in increasing order. -/
def primeList (p B : Nat) := (primePool p B).take (B*p)

theorem primeSupply (p B : Nat) :
    (primeList p B).length = B*p ∧ (primeList p B).Nodup ∧
    ∀ q ∈ primeList p B, PrimeModulus q ∧ p ≤ q ∧ q ≤ 64*(B*p)^2 := by
  refine ⟨?_, (List.take_sublist _ _).nodup (primePool_nodup p B), ?_⟩
  · unfold primeList
    rw [List.length_take]
    apply Nat.min_eq_left
    by_cases hp : 0 < p
    · by_cases hb : 0 < B
      · exact primePool_length p B hp hb
      · simp [show B = 0 by omega]
    · simp [show p = 0 by omega]
  · intro q hq
    obtain ⟨ub, prime, lb⟩ := mem_primePool.mp (List.mem_of_mem_take hq)
    exact ⟨prime, lb, ub⟩

/-- The number of candidate divisors in a full scan up to N, including
those skipped by short circuit evaluation of the test. -/
def divisorTrials (N : Nat) := ((List.range (N+1)).map fun q => q+1).sum

theorem divisorTrialBound (N : Nat) : divisorTrials N ≤ (N+1)^2 := by
  induction N with
  | zero => simp [divisorTrials]
  | succ n ih =>
    have step : divisorTrials (n+1) = divisorTrials n + (n+1+1) := by
      unfold divisorTrials
      rw [List.range_succ (n := n+1), List.map_append, List.sum_append]
      simp
    rw [step, Nat.pow_two]
    rw [Nat.pow_two] at ih
    grind

/-- One trial for each multiplier in each residue range. -/
theorem multiplierTrials (p B : Nat) :
    (primeList p B).sum ≤ 64*(B*p)^3 := by
  have aux : ∀ l : List Nat, (∀ q ∈ l, q ≤ 64*(B*p)^2) →
      l.sum ≤ 64*(B*p)^2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      intro h
      have h₁ := h q (by simp)
      have h₂ := ih fun r hr => h r (by simp [hr])
      rw [List.sum_cons, List.length_cons, Nat.mul_succ]
      omega
  have hs := primeSupply p B
  have h := aux (primeList p B) fun q hq => (hs.2.2 q hq).2.2
  rw [hs.1] at h
  rw [Nat.pow_succ, ← Nat.mul_assoc]
  exact h

/-- The 6/p bound with a computed prime list. There is no prime
distribution hypothesis in this statement. -/
theorem generatedPrimeBound {p B : Nat} {x y z : Int}
    (hp : 0 < p) (nonzero : x+y-z ≠ 0) (small : (x+y-z).natAbs < 2^B) :
    let qs := primeList p B
    0 < qs.prod * qs.length ∧
    p * passMass p qs.prod x y z qs ≤ 6 * (qs.prod * qs.length) := by
  obtain ⟨len, nd, spec⟩ := primeSupply p B
  exact primeListBound hp (fun q hq => (spec q hq).2.1) nd
    (fun q hq => (spec q hq).1) (Nat.le_of_eq len.symm) nonzero small

end MSSC.Filter
