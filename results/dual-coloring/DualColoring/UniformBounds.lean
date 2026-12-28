import DualColoring.UniformBase

/-!
# Uniform word-operation budget

The field tables and scalar schedule generation belong to the polynomial
summand. Keeping them separate gives a smaller coefficient on the search.
-/

namespace DualColoring.Uniform

def moveRate (q t : Nat) :=
  128*(q+1)*(t+1)^2 + 336*(t+1)^4*2^t

def rootRate (q N t : Nat) :=
  256*(N+1)^2 + (640*(N+1)^3*2^t + (16*(t+1) +
    (t * (64*(t+1) + moveRate q t + 4 + 4) +
      (1420*(t+1)^6*2^t + moveRate q t))))

def costRate (n q N t : Nat) :=
  2^35*(n+1)^4 + (1000*(n+1)^3 + (256*(n+1)^2 + (100*(t+1)^2*2^t +
    (N * (rootRate q N t + (1080*(t+1)^4*2^t + 16)) + 64*(t+1)^2))))

private theorem move_bound {n k t q : Nat} (hk : k ≤ n) (ht : t ≤ k)
    (hq : q ≤ (128*(n+1))^2) :
    moveRate q t ≤ 2097280*(n+1)^4 + 336*((n+1)^4 * 2^k) := by
  let z := n+1
  have hp : t+1 ≤ z := Nat.succ_le_succ (Nat.le_trans ht hk)
  have one : 1 ≤ z^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have u : q ≤ 16384*z^2 := by
    rw [Nat.mul_pow] at hq
    exact hq
  have q' : q+1 ≤ 16385*z^2 := by omega
  refine Nat.add_le_add ?_ ?_
  · have m := Nat.mul_le_mul (Nat.mul_le_mul_left 128 q') (Nat.pow_le_pow_left hp 2)
    refine Nat.le_trans m (Nat.le_of_eq ?_)
    change 128*(16385*z^2)*z^2 = 2097280*z^4
    rw [Nat.mul_assoc 128, Nat.mul_assoc 16385, ← Nat.pow_add, ← Nat.mul_assoc 128]
  · rw [Nat.mul_assoc 336]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hp 4)
      (Nat.pow_le_pow_right (by decide) ht))

private theorem root_bound {n k N t q : Nat} (hk : k ≤ n) (hn : N ≤ n)
    (ht : t ≤ k) (hq : q ≤ (128*(n+1))^2) :
    rootRate q N t ≤ 4200000*(n+1)^5 + 2732*((n+1)^6 * 2^k) := by
  let z := n+1
  have pos : 0 < z := Nat.succ_pos n
  have h1 : t+1 ≤ z := Nat.succ_le_succ (Nat.le_trans ht hk)
  have h2 : N+1 ≤ z := Nat.succ_le_succ hn
  have exp : 2^t ≤ 2^k := Nat.pow_le_pow_right (by decide) ht
  have m : moveRate q t ≤ 2097280*z^4 + 336*(z^4 * 2^k) := move_bound hk ht hq
  have b : 64*(t+1) + moveRate q t + 4 + 4 ≤ 2097352*z^4 + 336*(z^4 * 2^k) := by
    have hz : z ≤ z^4 := Nat.le_pow (by decide)
    omega
  have p : t * (64*(t+1) + moveRate q t + 4 + 4) ≤
      2097352*z^5 + 336*(z^5 * 2^k) := by
    refine Nat.le_trans (Nat.mul_le_mul (show t ≤ z by omega) b) (Nat.le_of_eq ?_)
    rw [Nat.mul_add, Nat.mul_left_comm z 2097352, Nat.mul_left_comm z 336,
      ← Nat.mul_assoc z, ← Nat.pow_succ']
  have a : (N+1)^2 ≤ z^5 := Nat.le_trans (Nat.pow_le_pow_left h2 2)
    (Nat.pow_le_pow_right pos (by decide))
  have c : (N+1)^3 * 2^t ≤ z^6 * 2^k := Nat.mul_le_mul
    (Nat.le_trans (Nat.pow_le_pow_left h2 3) (Nat.pow_le_pow_right pos (by decide))) exp
  have d : (t+1)^6 * 2^t ≤ z^6 * 2^k := Nat.mul_le_mul (Nat.pow_le_pow_left h1 6) exp
  have e : z ≤ z^5 := Nat.le_pow (by decide)
  have f : z^4 ≤ z^5 := Nat.pow_le_pow_right pos (by decide)
  have g : z^4 * 2^k ≤ z^6 * 2^k :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos (by decide))
  have h : z^5 * 2^k ≤ z^6 * 2^k :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos (by decide))
  change rootRate q N t ≤ 4200000*z^5 + 2732*(z^6 * 2^k)
  rw [rootRate, Nat.mul_assoc 640, Nat.mul_assoc 1420]
  omega

/-- The preprocessing term includes field construction. The coefficient
3912 of the exponential term is independent of the field size. -/
theorem rate_split {n k N t q : Nat} (hk : k ≤ n) (hn : N ≤ n)
    (ht : t ≤ k) (hq : q ≤ (128*(n+1))^2) :
    costRate n q N t ≤ (2^35 + 4201336)*(n+1)^6 + 3912*(n+1)^7*2^k := by
  let z := n+1
  have pos : 0 < z := Nat.succ_pos _
  have h1 : t+1 ≤ z := Nat.succ_le_succ (Nat.le_trans ht hk)
  have h2 : N ≤ z := Nat.le_trans hn (Nat.le_succ _)
  have exp : 2^t ≤ 2^k := Nat.pow_le_pow_right (by decide) ht
  have root : rootRate q N t ≤ 4200000*z^5 + 2732*(z^6 * 2^k) := root_bound hk hn ht hq
  have r : rootRate q N t + (1080*(t+1)^4*2^t + 16) ≤
      4200016*z^5 + 3812*(z^6 * 2^k) := by
    have one : 1 ≤ z^5 := Nat.one_le_pow _ _ pos
    have h : (t+1)^4 * 2^t ≤ z^6 * 2^k := Nat.mul_le_mul
      (Nat.le_trans (Nat.pow_le_pow_left h1 4) (Nat.pow_le_pow_right pos (by decide))) exp
    rw [Nat.mul_assoc 1080]
    omega
  have m : N * (rootRate q N t + (1080*(t+1)^4*2^t + 16)) ≤
      4200016*z^6 + 3812*(z^7 * 2^k) := by
    refine Nat.le_trans (Nat.mul_le_mul h2 r) (Nat.le_of_eq ?_)
    rw [Nat.mul_add, Nat.mul_left_comm z 4200016, Nat.mul_left_comm z 3812,
      ← Nat.mul_assoc z, ← Nat.pow_succ', ← Nat.pow_succ']
  have a : (t+1)^2 * 2^t ≤ z^7 * 2^k := Nat.mul_le_mul
    (Nat.le_trans (Nat.pow_le_pow_left h1 2) (Nat.pow_le_pow_right pos (by decide))) exp
  have b : (t+1)^2 ≤ z^6 := Nat.le_trans (Nat.pow_le_pow_left h1 2)
    (Nat.pow_le_pow_right pos (by decide))
  have c : z^2 ≤ z^6 := Nat.pow_le_pow_right pos (by decide)
  have d : z^3 ≤ z^6 := Nat.pow_le_pow_right pos (by decide)
  have e : z^4 ≤ z^6 := Nat.pow_le_pow_right pos (by decide)
  unfold costRate
  rw [Nat.mul_assoc 100, Nat.mul_assoc 3912]
  change 2^35*z^4 + (1000*z^3 + (256*z^2 + (100*((t+1)^2 * 2^t) +
    (N * (rootRate q N t + (1080*(t+1)^4*2^t + 16)) + 64*(t+1)^2)))) ≤
    (2^35 + 4201336)*z^6 + 3912*(z^7 * 2^k)
  omega

theorem rate_bound {n k N t q : Nat} (hk : k ≤ n) (hn : N ≤ n)
    (ht : t ≤ k) (hq : q ≤ (128*(n+1))^2) :
    costRate n q N t ≤ 2^36*(n+1)^7*2^k := by
  refine Nat.le_trans (rate_split hk hn ht hq) ?_
  have u : (n+1)^6 ≤ (n+1)^7 * 2^k := Nat.le_trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  rw [Nat.mul_assoc 3912, Nat.mul_assoc (2^36)]
  omega

/-- Strict bound for an address or counter in the charged computation. -/
theorem rate_word_bound {n k N t q : Nat} (hk : k ≤ n) (hn : N ≤ n)
    (ht : t ≤ k) (hq : q ≤ (128*(n+1))^2) :
    costRate n q N t < 2^(k + 36 + 7*(Nat.log2 (n+1)+1) + 1) := by
  let b := Nat.log2 (n+1)+1
  have le : n+1 ≤ 2^b := Nat.le_of_lt Nat.lt_log2_self
  refine Nat.lt_of_le_of_lt (rate_bound hk hn ht hq) ?_
  calc
    _ ≤ 2^36 * (2^b)^7 * 2^k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 7))
    _ = 2^(k + 36 + 7*b) := by
      rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
      congr 1
      rw [Nat.mul_comm b]
      omega
    _ < 2^(k + 36 + 7*b + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

end DualColoring.Uniform
