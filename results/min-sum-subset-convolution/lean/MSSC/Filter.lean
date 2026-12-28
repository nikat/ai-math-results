import Std

/-! The signed modular coordinate used in the mixed-block filter. -/
namespace MSSC.Filter

/-- Euclidean remainders allow signed table entries and multipliers. -/
def digit (p q a x : Int) : Int := p * ((a * x) % q) / q

def Pass (p q a x y z : Int) : Prop :=
  (digit p q a x + digit p q a y - digit p q a z) % p = 0 ∨
  (digit p q a x + digit p q a y - digit p q a z) % p = (-1 : Int) % p

instance (p q a x y z : Int) : Decidable (Pass p q a x y z) := by
  unfold Pass
  infer_instance

private def tail (p q a x : Int) := (p * ((a * x) % q)) % q

private theorem splitDigit (p q a x : Int) :
    p * (a * x) = q * (digit p q a x + p * (a * x / q)) + tail p q a x := by
  unfold digit tail
  have h := Int.mul_ediv_add_emod (p * ((a * x) % q)) q
  have k := congrArg (p * ·) (Int.mul_ediv_add_emod (a * x) q)
  grind

/-- The discrepancy between the scaled residual and the scaled sum
of digits lies strictly between -q and 2q, up to a multiple of p*q. -/
private theorem discrepancy (p q a x y z : Int) (hq : 0 < q) :
    ∃ k : Int,
      let r := (a * (x + y - z)) % q
      let d := digit p q a x + digit p q a y - digit p q a z
      (-q) < p * r - q * (d + p * k) ∧ p * r - q * (d + p * k) < 2*q := by
  let k := (a*x / q + a*y / q - a*z / q) - a*(x+y-z) / q
  refine ⟨k, ?_⟩
  dsimp only
  have hd : p * ((a * (x + y - z)) % q) -
      q * (digit p q a x + digit p q a y - digit p q a z + p * k) =
      tail p q a x + tail p q a y - tail p q a z := by
    have h₁ := splitDigit p q a x
    have h₂ := splitDigit p q a y
    have h₃ := splitDigit p q a z
    have h₄ := congrArg (p * ·) (Int.mul_ediv_add_emod (a * (x+y-z)) q)
    unfold k
    grind
  rw [hd]
  have b (v : Int) : 0 ≤ tail p q a v ∧ tail p q a v < q :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hq⟩
  have := b x
  have := b y
  have := b z
  omega

theorem noFalseNegative {p q a x y z : Int} (hp : 0 < p) (hq : 0 < q)
    (h : x + y = z) : Pass p q a x y z := by
  obtain ⟨k, h₁, h₂⟩ := discrepancy p q a x y z hq
  let d := digit p q a x + digit p q a y - digit p q a z
  have hz : x+y-z = 0 := by omega
  simp only [hz, Int.mul_zero, Int.zero_emod] at h₁ h₂
  have hl : -2 < d + p*k := by
    apply Int.lt_of_mul_lt_mul_left (a := q) _ (by omega)
    show q * -2 < q * (digit p q a x + digit p q a y - digit p q a z + p * k)
    omega
  have hr : d + p*k < 1 := by
    apply Int.lt_of_mul_lt_mul_left (a := q) _ (by omega)
    show q * (digit p q a x + digit p q a y - digit p q a z + p * k) < q * 1
    omega
  change d % p = 0 ∨ d % p = (-1 : Int) % p
  rw [← Int.add_mul_emod_self_left d p k]
  rcases (show d + p*k = 0 ∨ d + p*k = -1 by omega) with hd|hd
  · left
    rw [hd]
    exact Int.emod_eq_of_lt (Int.le_refl 0) hp
  · right
    rw [hd]

private theorem passOffset {p d : Int}
    (h : d % p = 0 ∨ d % p = (-1 : Int) % p) :
    ∃ n b : Int, d = p*n + b ∧ (b = 0 ∨ b = -1) := by
  rcases h with h|h
  · obtain ⟨n, hn⟩ := Int.dvd_of_emod_eq_zero h
    exact ⟨n, 0, by omega, Or.inl rfl⟩
  · obtain ⟨n, hn⟩ := Int.dvd_of_emod_eq_zero
      (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)
    exact ⟨n, -1, by omega, Or.inr rfl⟩

/-- A passing residual lies in the union of the two ends of the residue
interval. This formulation needs no field division or real numbers. -/
theorem shortArc {p q a x y z : Int} (hp : 0 < p) (hq : 0 < q)
    (pass : Pass p q a x y z) :
    let r := (a * (x+y-z)) % q
    p*r < 2*q ∨ p*(q-r) < 2*q := by
  let r := (a * (x+y-z)) % q
  obtain ⟨k, h₁, h₂⟩ := discrepancy p q a x y z hq
  obtain ⟨n, b, hd, hb⟩ := passOffset pass
  have bound : -2*q < p*r - (p*q)*(n+k) ∧ p*r - (p*q)*(n+k) < 2*q := by
    have heq : q * (digit p q a x + digit p q a y - digit p q a z + p*k) =
        (p*q)*(n+k) + q*b := by rw [hd]; grind
    rw [heq] at h₁ h₂
    rcases hb with hb|hb <;> rw [hb] at h₁ h₂ <;> unfold r <;> omega
  have hpq := Int.mul_pos hp hq
  by_cases hn : n+k ≤ 0
  · left
    have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hpq) hn
    change p*r < 2*q
    omega
  · right
    have lower := Int.mul_le_mul_of_nonneg_left (show 1 ≤ n+k by omega)
      (Int.le_of_lt hpq)
    change p*(q-r) < 2*q
    rw [Int.mul_sub]
    omega

/-- Finite population for the uniform multiplier at a fixed modulus. -/
def passingMultipliers (p q x y z : Int) : List Nat :=
  (List.range q.toNat).filter fun a => decide (Pass p q (a : Int) x y z)

private theorem residue_injective {q ρ : Int} (hq : 0 < q) (cop : Int.gcd q ρ = 1)
    {a b : Nat} (ha : a < q.toNat) (hb : b < q.toNat)
    (eq : (((a : Int) * ρ) % q).toNat = (((b : Int) * ρ) % q).toNat) :
    a = b := by
  have hn : q ≠ 0 := by omega
  have pa := Int.emod_nonneg ((a : Int) * ρ) hn
  have pb := Int.emod_nonneg ((b : Int) * ρ) hn
  have he : (a : Int) * ρ % q = (b : Int) * ρ % q := by omega
  have hd := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he)
  rw [← Int.sub_mul, ← Int.dvd_mul_gcd_iff_dvd_mul, cop] at hd
  have hd' : q ∣ ((a : Int) - b) := by simpa using hd
  have hm := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd')
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hm
  omega

private theorem residue_count {p q x y z : Int} (hp : 0 < p) (hq : 0 < q)
    (cop : Int.gcd q (x+y-z) = 1) :
    (passingMultipliers p q x y z).length ≤ 2 * (2*q / p).toNat + 1 := by
  let good := passingMultipliers p q x y z
  let residue (a : Nat) := (((a : Int) * (x+y-z)) % q).toNat
  have desc {a : Nat} (h : a ∈ good) : a < q.toNat ∧ Pass p q a x y z := by
    obtain ⟨ha, hb⟩ := List.mem_filter.mp h
    exact ⟨List.mem_range.mp ha, of_decide_eq_true hb⟩
  have nd : good.Nodup := List.filter_sublist.nodup List.nodup_range
  have distinct : (good.map residue).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ nd
    intro a b ha hb hab eq
    exact hab (residue_injective hq cop (desc ha).1 (desc hb).1 eq)
  let m := (2*q / p).toNat
  let arc := List.range (m+1) ++ ((List.range m).map fun i => q.toNat - 1 - i)
  have incl : good.map residue ⊆ arc := by
    intro i hi
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
    have bound := shortArc hp hq (desc ha).2
    let r := (a : Int) * (x+y-z) % q
    have pos : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have low : r < q := Int.emod_lt_of_pos _ hq
    change r.toNat ∈ arc
    apply List.mem_append.mpr
    rcases bound with h|h
    · left
      have hs : r ≤ 2*q / p := (Int.le_ediv_iff_mul_le hp).mpr (by rw [Int.mul_comm]; exact Int.le_of_lt h)
      apply List.mem_range.mpr
      unfold m
      omega
    · right
      have hs : q-r ≤ 2*q / p := (Int.le_ediv_iff_mul_le hp).mpr (by rw [Int.mul_comm]; exact Int.le_of_lt h)
      apply List.mem_map.mpr
      refine ⟨q.toNat - 1 - r.toNat, List.mem_range.mpr ?_, by omega⟩
      unfold m
      omega
  have len := distinct.length_le_of_subset incl
  simp only [arc, List.length_append, List.length_map, List.length_range] at len
  change good.length ≤ 2*m+1
  omega

/-- With a coprime residual there are at most 4q/p + 1 passing
multipliers among 0,...,q-1. The denominator has been cleared. -/
theorem coprimeCount {p q x y z : Int} (hp : 0 < p) (hq : 0 < q)
    (cop : Int.gcd q (x+y-z) = 1) :
    p * ((passingMultipliers p q x y z).length : Int) ≤ 4*q + p := by
  have h := residue_count hp hq cop
  have pos := Int.ediv_nonneg (a := 2*q) (by omega) (Int.le_of_lt hp)
  have step := Int.mul_le_mul_of_nonneg_left
    (show ((passingMultipliers p q x y z).length : Int) ≤ 2*(2*q / p)+1 by omega)
    (Int.le_of_lt hp)
  have hd := Int.ediv_mul_le (2*q) (Int.ne_of_gt hp)
  grind

/-- The moduli sharing a factor with a residual. -/
def exceptions (r : Nat) (qs : List Nat) :=
  qs.filter fun q => decide (q.gcd r ≠ 1)

private theorem gcdFactorsCoprime {a b : Nat} (h : Nat.Coprime a b) (r : Nat) :
    Nat.Coprime (a.gcd r) (b.gcd r) := by
  apply Nat.eq_one_of_dvd_one
  have h₁ := Nat.dvd_trans (Nat.gcd_dvd_left (a.gcd r) (b.gcd r)) (Nat.gcd_dvd_left a r)
  have h₂ := Nat.dvd_trans (Nat.gcd_dvd_right (a.gcd r) (b.gcd r)) (Nat.gcd_dvd_left b r)
  have hd := Nat.dvd_gcd h₁ h₂
  rw [h.gcd_eq_one] at hd
  exact hd

private theorem coprimeProd {k : Nat} {xs : List Nat}
    (h : ∀ x ∈ xs, Nat.Coprime k x) : Nat.Coprime k xs.prod := by
  induction xs with
  | nil => exact Nat.coprime_one_right k
  | cons a xs ih =>
    rw [List.prod_cons]
    exact (h a (by simp)).mul_right (ih fun x hx => h x (by simp [hx]))

private theorem gcdProdDvd {r : Nat} {qs : List Nat} (pair : qs.Pairwise Nat.Coprime) :
    (qs.map fun q => q.gcd r).prod ∣ r := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨h, hp⟩ := List.pairwise_cons.mp pair
    rw [List.map_cons, List.prod_cons]
    have cop : Nat.Coprime (q.gcd r) (qs.map fun t => t.gcd r).prod := by
      apply coprimeProd
      intro v hv
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
      exact gcdFactorsCoprime (h t ht) r
    exact cop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right q r) (ih hp)

private theorem prodLower {r : Nat} (pos : 0 < r) {qs : List Nat}
    (h : ∀ q ∈ qs, q.gcd r ≠ 1) :
    2 ^ qs.length ≤ (qs.map fun q => q.gcd r).prod := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hg := Nat.gcd_pos_of_pos_right q pos
    have hn := h q (by simp)
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm, List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (by omega) (ih fun t ht => h t (by simp [ht]))

/-- Pairwise coprimality suffices even if the moduli are composite.
Every exceptional modulus contributes its own coprime factor of size
at least two to the absolute residual. -/
theorem fewExceptions {r B : Nat} {qs : List Nat}
    (pos : 0 < r) (small : r < 2^B) (pair : qs.Pairwise Nat.Coprime) :
    (exceptions r qs).length < B := by
  let bad := exceptions r qs
  have allBad : ∀ q ∈ bad, q.gcd r ≠ 1 := by
    intro q hq
    exact of_decide_eq_true (List.mem_filter.mp hq).2
  have pairBad : bad.Pairwise Nat.Coprime := List.Pairwise.filter _ pair
  have h : 2 ^ bad.length ≤ r :=
    Nat.le_trans (prodLower pos allBad) (Nat.le_of_dvd pos (gcdProdDvd pairBad))
  apply Nat.lt_of_not_ge
  intro hb
  have : 2 ^ B ≤ 2 ^ bad.length := Nat.pow_le_pow_right (by decide) hb
  omega

/-- With a common multiple D of the moduli, the two-stage uniform
experiment has denominator D * qs.length. This sum is its numerator. -/
def passMass (p D : Nat) (x y z : Int) (qs : List Nat) :=
  (qs.map fun q : Nat => (D / q) * (passingMultipliers p q x y z).length).sum

private theorem singleMass {p q D : Nat} {x y z : Int}
    (hp : 0 < p) (hq : p ≤ q) (hd : q ∣ D) :
    p * (D / q * (passingMultipliers p q x y z).length) ≤
    5 * D + if q.gcd (x+y-z).natAbs ≠ 1 then p * D else 0 := by
  split
  next =>
    have h : (passingMultipliers p q x y z).length ≤ q := by
      unfold passingMultipliers
      simpa only [List.length_range, Int.toNat_natCast] using
        (List.length_filter_le (fun a : Nat => decide (Pass p q (a : Int) x y z))
          (List.range (q : Int).toNat))
    have h₁ := Nat.mul_le_mul_left (D / q) h
    rw [Nat.div_mul_cancel hd] at h₁
    exact Nat.le_trans (Nat.mul_le_mul_left p h₁) (Nat.le_add_left ..)
  next h =>
    have cop : Int.gcd (q : Int) (x+y-z) = 1 := by
      rw [Int.gcd, Int.natAbs_natCast]
      exact Decidable.not_not.mp h
    have h₁ := coprimeCount (p := p) (by omega) (by omega) cop
    have h₂ : p * (passingMultipliers p q x y z).length ≤ 5*q := by
      rw [← Int.natCast_mul] at h₁
      omega
    have h₃ := Nat.mul_le_mul_left (D / q) h₂
    rw [Nat.mul_left_comm, Nat.mul_left_comm (D / q) 5, Nat.div_mul_cancel hd] at h₃
    omega

private theorem massBound {p D : Nat} {x y z : Int} {qs : List Nat}
    (hp : 0 < p) (large : ∀ q ∈ qs, p ≤ q) (common : ∀ q ∈ qs, q ∣ D) :
    p * passMass p D x y z qs ≤ 5*D*qs.length + p*D*(exceptions (x+y-z).natAbs qs).length := by
  induction qs with
  | nil => simp [passMass, exceptions]
  | cons q qs ih =>
    have h := singleMass (x := x) (y := y) (z := z) hp (large q (by simp)) (common q (by simp))
    have t := ih (fun m hm => large m (by simp [hm])) (fun m hm => common m (by simp [hm]))
    simp only [passMass, List.map_cons, List.sum_cons, Nat.mul_add, exceptions,
      List.filter_cons, decide_eq_true_eq, List.length_cons] at t ⊢
    split <;> rename_i hc <;> simp [hc] at h <;> simp [Nat.mul_add] at t ⊢ <;> omega

private theorem modulusDividesProduct {qs : List Nat} {q : Nat} (h : q ∈ qs) : q ∣ qs.prod := by
  induction qs with
  | nil => simp at h
  | cons a qs ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp h with h|h
    · subst q
      exact Nat.dvd_mul_right ..
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left ..)

/-- The cleared version of the 6/p passing probability bound for any
nonzero residual with fewer than 2^B possible positive magnitudes. -/
theorem averagedCount {p B : Nat} {x y z : Int} {qs : List Nat}
    (hp : 0 < p) (large : ∀ q ∈ qs, p ≤ q)
    (pair : qs.Pairwise Nat.Coprime) (many : B*p ≤ qs.length)
    (nonzero : x+y-z ≠ 0) (small : (x+y-z).natAbs < 2^B) :
    p * passMass p qs.prod x y z qs ≤ 6 * (qs.prod * qs.length) := by
  have bad := fewExceptions (by omega) small pair
  have h := Nat.le_trans (Nat.mul_le_mul_right p (Nat.le_of_lt bad)) many
  have hk := Nat.mul_le_mul_right qs.prod h
  have bound := massBound (x := x) (y := y) (z := z) hp large (fun _ h => modulusDividesProduct h)
  grind

/-- Elementary definition so that the prime-list specialization uses Std only. -/
def PrimeModulus (q : Nat) : Prop :=
  2 ≤ q ∧ ∀ d : Nat, d ∣ q → d = 1 ∨ d = q

private theorem primePairs {qs : List Nat} (nd : qs.Nodup)
    (prime : ∀ q ∈ qs, PrimeModulus q) : qs.Pairwise Nat.Coprime := by
  refine List.Pairwise.imp_of_mem ?_ nd
  intro a b ha hb ne
  rcases (prime a ha).2 _ (Nat.gcd_dvd_left a b) with h|h
  · exact h
  rcases (prime b hb).2 _ (Nat.gcd_dvd_right a b) with g|g
  · exact g
  exact False.elim (ne (h.symm.trans g))

/-- Uniform choice of a distinct prime from qs, then of a multiplier
in its residue range. The probability bound 6/p is stated using a
strictly positive common denominator and an integer inequality. -/
theorem primeListBound {p B : Nat} {x y z : Int} {qs : List Nat}
    (hp : 0 < p) (large : ∀ q ∈ qs, p ≤ q)
    (nd : qs.Nodup) (prime : ∀ q ∈ qs, PrimeModulus q)
    (many : B*p ≤ qs.length)
    (nonzero : x+y-z ≠ 0) (small : (x+y-z).natAbs < 2^B) :
    0 < qs.prod * qs.length ∧
    p * passMass p qs.prod x y z qs ≤ 6 * (qs.prod * qs.length) := by
  have pair := primePairs nd prime
  have hb : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _)
    (fewExceptions (by omega) small pair)
  have len := Nat.lt_of_lt_of_le (Nat.mul_pos hb hp) many
  have prodPos : ∀ l : List Nat, (∀ q ∈ l, p ≤ q) → 0 < l.prod := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      intro h
      rw [List.prod_cons]
      exact Nat.mul_pos (Nat.lt_of_lt_of_le hp (h q (by simp))) (ih fun k hk => h k (by simp [hk]))
  exact ⟨Nat.mul_pos (prodPos qs large) len, averagedCount hp large pair many nonzero small⟩

end MSSC.Filter
