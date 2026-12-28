import Std

/-!
Finite schedules with sublinear losses. The phase estimates are hypotheses.
The proofs here combine them and round the two binary exponents using
integer inequalities. They make no assertion that a RAM program attains
the phase estimates.
-/
namespace MSSC.Schedule

/-- Discrete little-o of n for a nonnegative bit overhead. -/
def Sublinear (e : Nat → Nat) : Prop :=
  ∀ A : Nat, 0 < A → ∃ N : Nat, ∀ n : Nat, N ≤ n → A * e n ≤ n

variable {e f : Nat → Nat}

theorem constSublinear (c : Nat) : Sublinear (fun _ => c) := by
  intro A _
  exact ⟨A * c, fun _ h => h⟩

theorem Sublinear.mono (h : Sublinear f) (le : ∀ n, e n ≤ f n) : Sublinear e := by
  intro A pos
  obtain ⟨N, above⟩ := h A pos
  exact ⟨N, fun n hn => Nat.le_trans (Nat.mul_le_mul_left A (le n)) (above n hn)⟩

theorem Sublinear.add (he : Sublinear e) (hf : Sublinear f) :
    Sublinear (fun n => e n + f n) := by
  intro A pos
  obtain ⟨N, hN⟩ := he (2 * A) (by omega)
  obtain ⟨M, hM⟩ := hf (2 * A) (by omega)
  refine ⟨max N M, ?_⟩
  intro n hn
  have p := hN n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have q := hM n (Nat.le_trans (Nat.le_max_right _ _) hn)
  rw [Nat.mul_assoc] at p q
  rw [Nat.mul_add]
  omega

theorem Sublinear.scale (h : Sublinear e) (k : Nat) :
    Sublinear (fun n => k * e n) := by
  intro A pos
  obtain ⟨N, above⟩ := h (A * k + 1) (by omega)
  refine ⟨N, ?_⟩
  intro n hn
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) (above n hn)

theorem sumSublinear (es : List (Nat → Nat)) (h : ∀ g ∈ es, Sublinear g) :
    Sublinear (fun n => (es.map (fun g => g n)).sum) := by
  induction es with
  | nil => exact constSublinear 0
  | cons g es ih =>
    have tail := ih (fun f hf => h f (List.mem_cons.mpr (Or.inr hf)))
    simpa only [List.map_cons, List.sum_cons] using
      (h g List.mem_cons_self).add tail

/-- An explicit cutoff for the quotient overhead. -/
theorem quotientSublinear : Sublinear (fun n => n / (n + 2).log2) := by
  intro A _
  refine ⟨2 ^ A, ?_⟩
  intro n hn
  have high : A ≤ (n + 2).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  exact Nat.le_trans (Nat.mul_le_mul_right _ high) (Nat.mul_div_le n _)

theorem quotientLoss (k : Nat) : Sublinear (fun n => k * (n / (n + 2).log2 + 1)) :=
  (quotientSublinear.add (constSublinear 1)).scale k

/-- Beyond ten, the cube grows by a factor at most (5/4)^3 < 2. -/
private theorem cube_le_pow {j : Nat} (hj : 10 ≤ j) : j ^ 3 ≤ 2 ^ j := by
  induction hj with
  | refl => decide
  | @step j h ih =>
    have lower : 10 ≤ j := h
    have scale := Nat.pow_le_pow_left (show 4 * (j+1) ≤ 5 * j by omega) 3
    rw [Nat.mul_pow, Nat.mul_pow] at scale
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4 ^ 3)
    calc
      4 ^ 3 * (j+1) ^ 3 ≤ 5 ^ 3 * j ^ 3 := scale
      _ ≤ (4 ^ 3 * 2) * 2 ^ j := Nat.mul_le_mul (by decide) ih
      _ = 4 ^ 3 * 2 ^ (j+1) := by rw [Nat.pow_succ 2 j, Nat.mul_assoc, Nat.mul_comm 2]

private theorem sqrt_lower {n t : Nat} (sq : t ^ 2 ≤ n) : t ≤ n.sqrt := by
  apply Nat.le_of_not_gt
  intro bad
  rw [Nat.pow_two] at sq
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul bad bad) sq)
    (Nat.lt_succ_sqrt n)

/-- The cutoff 2^max(10,(4A)^2) suffices for an arbitrary test factor A. -/
theorem sqrtLogSublinear : Sublinear (fun n => (n.sqrt + 1) * (n.log2 + 1)) := by
  intro A pos
  refine ⟨2 ^ max 10 ((4 * A) ^ 2), ?_⟩
  intro n hn
  have nonzero : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hn)
  have high := (Nat.le_log2 nonzero).mpr hn
  obtain ⟨large, enough⟩ := Nat.max_le.mp high
  have bound : 4 * A * n.log2 ≤ n.sqrt := by
    apply sqrt_lower
    calc
      (4 * A * n.log2) ^ 2 = (4 * A) ^ 2 * n.log2 ^ 2 := Nat.mul_pow _ _ _
      _ ≤ n.log2 * n.log2 ^ 2 := Nat.mul_le_mul_right _ enough
      _ = n.log2 ^ 3 := by rw [Nat.mul_comm, Nat.pow_succ n.log2 2]
      _ ≤ 2 ^ n.log2 := cube_le_pow large
      _ ≤ n := Nat.log2_self_le nonzero
  have positiveRoot : 0 < n.sqrt :=
    Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by decide) pos) (by omega)) bound
  calc
    A * ((n.sqrt + 1) * (n.log2 + 1)) ≤ A * ((2 * n.sqrt) * (2 * n.log2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
    _ = (4 * A * n.log2) * n.sqrt := by
      rw [show (4 : Nat) = 2 * 2 by decide]
      ac_rfl
    _ ≤ n.sqrt * n.sqrt := Nat.mul_le_mul_right _ bound
    _ ≤ n := Nat.sqrt_le n

theorem sqrtLogLoss (k : Nat) :
    Sublinear (fun n => k * (n.sqrt + 1) * (n.log2 + 1)) := by
  simpa only [Nat.mul_assoc] using sqrtLogSublinear.scale k

/-- The maximum covers the finite exceptional prefix, including n = 0. -/
def earlyCap (e : Nat → Nat) (N : Nat) : Nat :=
  (0 :: (List.range N).map (fun i => e i * 3000000)).max (by simp)

theorem Sublinear.uniformLoss (h : Sublinear e) :
    ∃ K : Nat, ∀ n : Nat, e n * 3000000 ≤ n + K := by
  obtain ⟨N, above⟩ := h 3000000 (by decide)
  refine ⟨earlyCap e N, ?_⟩
  intro n
  by_cases hn : N ≤ n
  · rw [Nat.mul_comm]
    exact Nat.le_trans (above n hn) (Nat.le_add_right _ _)
  · have mem : e n * 3000000 ∈ 0 :: (List.range N).map (fun i => e i * 3000000) :=
      List.mem_cons.mpr (Or.inr (List.mem_map_of_mem (f := fun i => e i * 3000000)
        (List.mem_range.mpr (by omega : n < N))))
    exact Nat.le_trans (List.le_max_of_mem mem) (Nat.le_add_left _ _)

private theorem roundRate {a b : Nat} (gap : a ≤ b * 1000) (n : Nat) :
    a * n / 1000000000 ≤ b * n / 1000000 := by
  calc
    a * n / 1000000000 ≤ b * 1000 * n / 1000000000 :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ gap)
    _ = b * n * 1000 / 1000 / 1000000 := by
      rw [Nat.mul_right_comm b 1000 n, Nat.div_div_eq_div_mul]
    _ = b * n / 1000000 := by rw [Nat.mul_div_cancel _ (by decide : 0 < 1000)]

/-- One constant K for both bounds, independent of input size and precision. -/
theorem uniformCaps (h : Sublinear e) :
    ∃ K : Nat, ∀ n β d x y : Nat,
      x ≤ (n+β+2)^d * 2^(1484513816*n/1000000000 + e n) →
      y ≤ (n+β+2)^d * 2^(1371616630*n/1000000000 + e n) →
      e n * 3000000 ≤ n + K ∧
      x ≤ (n+β+2)^d * 2^(1484514*n/1000000 + e n) ∧
      y ≤ (n+β+2)^d * 2^(1371800*n/1000000 + e n) := by
  obtain ⟨K, small⟩ := h.uniformLoss
  refine ⟨K, ?_⟩
  intro n β d x y tx sy
  refine ⟨small n, Nat.le_trans tx ?_, Nat.le_trans sy ?_⟩
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.add_le_add_right (roundRate (by decide : 1484513816 ≤ 1484514 * 1000) n) _))
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.add_le_add_right (roundRate (by decide : 1371616630 ≤ 1371800 * 1000) n) _))

/-- A phase is a pair of upper bounds on time and simultaneous live space.
The second component includes anything retained from earlier phases.
The number of phases and the per-phase costs have separate allowances. -/
def Accounts (n β d r extra visits x y : Nat) (stages : List (Nat × Nat)) : Prop :=
  x ≤ (stages.map Prod.fst).sum ∧
  y ≤ (0 :: stages.map Prod.snd).max (by simp) ∧
  stages.length ≤ (n+β+2)^r * 2^visits ∧
  ∀ z ∈ stages,
    z.1 ≤ (n+β+2)^d * 2^(1484513816*n/1000000000 + extra) ∧
    z.2 ≤ (n+β+2)^d * 2^(1371616630*n/1000000000 + extra)

private theorem sumCap {L : List (Nat × Nat)} {t : Nat}
    (cap : ∀ z ∈ L, z.1 ≤ t) :
    (L.map Prod.fst).sum ≤ t * L.length := by
  induction L with
  | nil => simp
  | cons z L ih =>
    have tail := ih (fun w hw => cap w (List.mem_cons.mpr (Or.inr hw)))
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact Nat.add_le_add tail (cap z List.mem_cons_self)

private theorem peakCap {L : List (Nat × Nat)} {s : Nat}
    (cap : ∀ z ∈ L, z.2 ≤ s) :
    (0 :: L.map Prod.snd).max (by simp) ≤ s := by
  apply (List.max_le_iff _).mpr
  intro t ht
  rcases List.mem_cons.mp ht with rfl | mem
  · exact Nat.zero_le _
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp mem
    exact cap z hz

/-- Only the time bound needs the multiplier for the number of phases. -/
theorem aggregate {n β d r extra visits x y : Nat} {stages : List (Nat × Nat)}
    (h : Accounts n β d r extra visits x y stages) :
    x ≤ (n+β+2)^(d+r) * 2^(1484513816*n/1000000000 + (extra + visits)) ∧
    y ≤ (n+β+2)^d * 2^(1371616630*n/1000000000 + extra) := by
  obtain ⟨hx, hy, repetitions, phase⟩ := h
  refine ⟨?_, Nat.le_trans hy (peakCap (fun z hz => (phase z hz).2))⟩
  have elapsed := Nat.le_trans hx (sumCap (fun z hz => (phase z hz).1))
  refine Nat.le_trans elapsed (Nat.le_trans (Nat.mul_le_mul_left _ repetitions) ?_)
  rw [Nat.pow_add _ d r, ← Nat.add_assoc _ extra visits, Nat.pow_add 2 _ visits]
  exact Nat.le_of_eq (by ac_rfl)

/-- Uniform simultaneous caps, with a single exponent loss shared by both
inequalities. The polynomial degree is d+r for the composed schedule. -/
theorem scheduleCaps (he : Sublinear e) (hf : Sublinear f) :
    ∃ K : Nat, ∀ (n β d r x y : Nat) (stages : List (Nat × Nat)),
      Accounts n β d r (e n) (f n) x y stages →
      (e n + f n) * 3000000 ≤ n + K ∧
      x ≤ (n+β+2)^(d+r) * 2^(1484514*n/1000000 + (e n + f n)) ∧
      y ≤ (n+β+2)^(d+r) * 2^(1371800*n/1000000 + (e n + f n)) := by
  obtain ⟨K, caps⟩ := uniformCaps (he.add hf)
  refine ⟨K, ?_⟩
  intro n β d r x y stages account
  obtain ⟨tx, sy⟩ := aggregate account
  apply caps n β (d+r) x y tx
  exact Nat.le_trans sy (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by omega : 0 < n+β+2) (Nat.le_add_right d r))
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.add_le_add_left (Nat.le_add_right (e n) (f n)) _)))

end MSSC.Schedule
