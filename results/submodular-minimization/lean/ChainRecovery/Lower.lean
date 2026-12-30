module

public import ChainRecovery.Random

/-!
# An explicit lower bound at every success probability
-/

@[expose] public section
noncomputable section

open Finset

namespace ChainRecovery

variable {n : ℕ}

variable {Ω α : Type} {P : Law Ω} {read : α → Row n → Prop}
  {T : Ω → Tree n α} {q : ℕ} {s : ℝ}

/-- Number of edges of the balanced complete bipartite graph. -/
def pairs (n : ℕ) := (n - n/2) * (n/2)

theorem pairs_bounds (n : ℕ) :
    ((n:ℝ)^2-1)/4 ≤ pairs n ∧ (pairs n : ℝ) ≤ (n:ℝ)^2/4 := by
  have ha : ((n - n/2:ℕ):ℝ) + ((n/2:ℕ):ℝ) = n := by
    exact_mod_cast (by omega : n - n/2 + n/2 = n)
  have hb : 0 ≤ ((n - n/2:ℕ):ℝ) - ((n/2:ℕ):ℝ) := by
    apply sub_nonneg.mpr
    exact_mod_cast (by omega : n/2 ≤ n - n/2)
  have hc : ((n - n/2:ℕ):ℝ) - ((n/2:ℕ):ℝ) ≤ 1 := by
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (by omega : n - n/2 ≤ 1 + n/2)
  rw [pairs, Nat.cast_mul]
  generalize ((n - n/2:ℕ):ℝ) = a at *
  generalize ((n/2:ℕ):ℝ) = b at *
  rw [← ha]
  constructor
  · nlinarith [mul_nonneg hb (sub_nonneg.mpr hc)]
  nlinarith [sq_nonneg (a-b)]

namespace Hard

private theorem strip (a b t : ℕ) (ht : 0 < t) :
    ((a:ℝ)*b) - (a+b:ℝ)*(t-1:ℝ) ≤
      ((a + 1 - t:ℕ):ℝ) * ((b + 1 - t:ℕ):ℝ) ∧
    ((a + 1 - t:ℕ):ℝ) * ((b + 1 - t:ℕ):ℝ) ≤ ((a:ℝ)*b) := by
  have hx : ((a+1-t:ℕ):ℝ) ≤ a := by exact_mod_cast (by omega : a+1-t ≤ a)
  have hy : ((b+1-t:ℕ):ℝ) ≤ b := by exact_mod_cast (by omega : b+1-t ≤ b)
  have hu : (a:ℝ)+1 ≤ ((a+1-t:ℕ):ℝ) + t := by exact_mod_cast (by omega : a+1 ≤ a+1-t+t)
  have hv : (b:ℝ)+1 ≤ ((b+1-t:ℕ):ℝ) + t := by exact_mod_cast (by omega : b+1 ≤ b+1-t+t)
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  refine ⟨?_,mul_le_mul hx hy (by positivity) (by positivity)⟩
  linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg b : (0:ℝ) ≤ b),
    mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (a+1-t) : (0:ℝ) ≤ ((a+1-t:ℕ):ℝ)),
    mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr ht')]

private theorem root_bound {p y : ℝ} (hp : 0 ≤ p) (hy : 0 ≤ y) (hs : 0 < s)
    {t : ℕ} (ht : 0 < t) (h : s * p^t ≤ y^t) :
    (1+Real.log s/t)*p ≤ y := by
  by_cases hr : 0 < 1+Real.log s/t
  · have ht' : (0:ℝ) < t := by exact_mod_cast ht
    have hpow : (1+Real.log s/t)^t ≤ s := by
      by_contra! hgt
      have hh := Real.log_lt_log hs hgt
      rw [Real.log_pow] at hh
      have hlog := Real.log_le_sub_one_of_pos hr
      have hmul := mul_le_mul_of_nonneg_left hlog ht'.le
      rw [add_sub_cancel_left,mul_div_cancel₀ _ ht'.ne'] at hmul
      exact hh.not_ge hmul
    apply (pow_le_pow_iff_left₀ (mul_nonneg hr.le hp) hy ht.ne').mp
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right hpow (pow_nonneg hp t)).trans h
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hr) hp) hy

theorem success_le_one (h : Reliable P read T q s) : s ≤ 1 := by
  have hh := finite_lower h 0
  have he : family (bottom n) 0 = {∅} := by
    ext M
    rw [mem_family,card_eq_zero,mem_singleton]
    exact ⟨And.right,fun hm => ⟨hm.symm ▸ empty_matching _,hm⟩⟩
  simpa [he] using hh

theorem at_size (h : Reliable P read T q s) (hs : 0 < s) (t : ℕ) (ht : 0 < t) :
    (pairs n:ℝ) + n - (n+1:ℝ)*t - pairs n*(-Real.log s)/t ≤ q := by
  have hh := root_bound (by positivity) (by positivity) hs ht (finite_power h hs.le t)
  obtain ⟨hl,hu⟩ := strip (n-n/2) (n/2) t ht
  have ha : ((n - n/2:ℕ):ℝ) + ((n/2:ℕ):ℝ) = n := by
    exact_mod_cast (by omega : n - n/2 + n/2 = n)
  rw [ha] at hl
  have hlog := Real.log_nonpos hs.le (success_le_one h)
  have hd : 0 ≤ -Real.log s/t := div_nonneg (neg_nonneg.mpr hlog) (Nat.cast_nonneg _)
  rw [pairs, Nat.cast_mul, mul_div_assoc,neg_div]
  rw [neg_div] at hd
  linarith only [hl, hh, mul_le_mul_of_nonneg_left hu hd]

private theorem balance (p n L : ℝ) (hp : 0 ≤ p) (hn : 0 ≤ n) (hL : 0 ≤ L) :
    ∃ t : ℕ, 0 < t ∧
      (n+1)*t + p*L/t ≤ (n+1) + 2*Real.sqrt (p*(n+1)*L) := by
  let r := Real.sqrt (p*L/(n+1))
  let t := ⌊r⌋₊+1
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have ht : 0 < t := Nat.succ_pos _
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have ha : r ≤ (t:ℝ) := by simpa [t] using (Nat.lt_floor_add_one r).le
  have hb : (t:ℝ) ≤ r+1 := by simpa [t] using add_le_add_left (Nat.floor_le hr) 1
  have hc : r^2*(n+1) = p*L := by
    rw [show r^2 = p*L/(n+1) from Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
  have hd : Real.sqrt (p*(n+1)*L) = (n+1)*r := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (n+1)*r)]
    congr 1
    linarith only [congrArg (fun x => x*(n+1)) hc]
  have he : p*L/t ≤ (n+1)*r := by
    apply (div_le_iff₀ ht').mpr
    linarith only [hc,mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (n+1)*r)]
  refine ⟨t,ht,?_⟩
  rw [hd]
  linarith only [he,mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ n+1)]

end Hard

/-- A quantitative lower bound. In particular the cap may apply just to
successful runs. No bound on the length of an unsuccessful run is needed. -/
theorem lower_explicit (h : Reliable P read T q s) (hs : 0 < s) :
    (pairs n:ℝ) - 1 - 2*Real.sqrt ((pairs n:ℝ)*(n+1)*(-Real.log s)) ≤ q := by
  have hL := neg_nonneg.mpr (Real.log_nonpos hs.le (Hard.success_le_one h))
  obtain ⟨t,ht,hb⟩ := Hard.balance (pairs n) n _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hL
  linarith only [hb,Hard.at_size h hs t ht]


private theorem lower_cutoff (C ε : ℝ) (hC : 0 ≤ C) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      (1/4-ε)*(n:ℝ)^2 ≤
        (pairs n:ℝ) - 1 - 2*Real.sqrt ((pairs n:ℝ)*(n+1)*C) := by
  obtain ⟨a,ha⟩ := exists_nat_ge (8*C/ε^2)
  obtain ⟨b,hb⟩ := exists_nat_ge (4/ε)
  refine ⟨max 1 (max a b),?_⟩
  intro n hn
  obtain ⟨hn',hn⟩ := max_le_iff.mp hn
  obtain ⟨hna,hnb⟩ := max_le_iff.mp hn
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have h₂ : (n:ℝ)+1 ≤ 2*n := by linarith
  have h₃ : C ≤ ε^2*n/8 := by
    linarith only [(div_le_iff₀ (by positivity : 0 < ε^2)).mp (ha.trans (Nat.cast_le.mpr hna))]
  have h₄ : 4 ≤ (n:ℝ)*ε := (div_le_iff₀ he).mp (hb.trans (Nat.cast_le.mpr hnb))
  have h₅ : 4 ≤ (n:ℝ)^2*ε := by
    linarith only [h₁,mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg n)]
  obtain ⟨hl,hu⟩ := pairs_bounds n
  have hs : Real.sqrt ((pairs n:ℝ)*(n+1)*C) ≤ ε*(n:ℝ)^2/4 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    calc
      _ ≤ (n:ℝ)^2/4 * (2*n) * (ε^2*n/8) := by gcongr
      _ = _ := by ring
  linarith only [h₅,hl,hs]

/-- For each fixed positive success probability, the leading constant is at
least one quarter. The threshold is uniform over all algorithms and decoders. -/
theorem lower (s ε : ℝ) (hs : 0 < s) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {Ω α : Type} (P : Law Ω) (read : α → Row n → Prop)
      (T : Ω → Tree n α) (q : ℕ), Reliable P read T q s →
        (1/4-ε)*(n:ℝ)^2 ≤ q := by
  obtain ⟨N,hN⟩ := lower_cutoff (max 0 (-Real.log s)) ε (le_max_left _ _) he
  refine ⟨N,?_⟩
  intro n hn Ω α P read T q h
  have hC := neg_nonneg.mpr (Real.log_nonpos hs.le (Hard.success_le_one h))
  have hc := hN n hn
  rw [max_eq_right hC] at hc
  exact hc.trans (lower_explicit h hs)

end ChainRecovery
