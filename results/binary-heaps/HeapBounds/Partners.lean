import HeapBounds.FifteenProof
import HeapBounds.ReadyFees

/-! # Matching held pairs and ready partners

The greedy order takes increasing codes other than 13 and 18, then 18,
then 13. Among the remaining partners we first take as many mixed pairs
as possible. For the subsequent sorted list we count aligned pairs inside
the run of code 13, retaining the exact integer endpoints.
-/

namespace HeapBounds.Inventory.Lower.Fifteen.Allocation
open Filter Topology Finset
noncomputable section

namespace Partners

/-- Counts are taken over all nonheld rows, including crossing pairs. -/
def tally (P : ℕ → Bool) : Raw := fun k s =>
  ∑ i : Fin (2^k), match allRows k i s with
    | none => 0
    | some r => if P (code (marks r.a) (marks r.b) (observe r.x r.a r.b)) then 1 else 0

def indicatorOf (P : ℕ → Bool) (c : ℕ) : ℝ := if P c then 1 else 0

theorem norm_tally (P : ℕ → Bool) : norm (tally P) = value15 allRows (indicatorOf P) := by
  funext k s
  unfold norm units tally value15
  rw [Nat.cast_sum,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold read
  cases allRows k i s <;> simp [indicatorOf,mul_ite]

def byCode (j : ℕ) : Raw := tally (fun c => c == j)

theorem norm_byCode (j : ℕ) : norm (byCode j) = value15 allRows (hit j) := by
  rw [byCode,norm_tally]
  congr 1
  funext c
  simp [indicatorOf,hit]

def before (n c : ℕ) : Bool := decide (c < n ∧ c ≠ 13 ∧ c ≠ 18)
def prior (n : ℕ) : Raw := tally (before n)
def booking (n : ℕ) : Raw := fun k s => min (prior n k s) (held k s)
def excess (n : ℕ) : Raw := fun k s => prior n k s - booking n k s

theorem norm_prior (n : ℕ) :
    norm (prior n) = value15 allRows (indicatorOf (before n)) :=
  norm_tally _

theorem norm_others : norm (prior 35) = actualReady.others := by
  rw [norm_prior]
  funext k s
  change value15 allRows _ k s = value15 allRows (fun _ => 1) k s -
    value15 allRows (hit 13) k s - value15 allRows (hit 18) k s
  simp only [value15,← sub_div,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold read
  split
  · ring
  · simp only [indicatorOf,before,decide_eq_true_eq,code_lt,true_and,hit]
    split_ifs <;> first | ring1 | omega

theorem normalize_min (X Y : Raw) :
    norm (fun k s => min (X k s) (Y k s)) = fun k s => min (norm X k s) (norm Y k s) := by
  funext k s
  dsimp only [norm,units]
  rcases le_total (X k s) (Y k s) with l|l
  · rw [min_eq_left l,min_eq_left]
    exact div_le_div_of_nonneg_right (by gcongr) (by positivity)
  · rw [min_eq_right l,min_eq_right]
    exact div_le_div_of_nonneg_right (by gcongr) (by positivity)

theorem normalize_sub (X Y : Raw) (h : ∀ k s, Y k s ≤ X k s) :
    norm (fun k s => X k s - Y k s) = fun k s => norm X k s - norm Y k s := by
  funext k s
  simp only [norm,units,Nat.cast_sub (h k s),mul_sub,sub_div]

theorem booking_le (n k : ℕ) (s : Sample k) : booking n k s ≤ prior n k s :=
  min_le_left _ _

theorem norm_booking : norm (booking 35) = actualReady.first := by
  unfold booking
  rw [normalize_min,norm_others]
  funext k s
  exact min_comm _ _

theorem norm_excess (n : ℕ) :
    norm (excess n) = fun k s => norm (prior n) k s - norm (booking n) k s :=
  normalize_sub _ _ (booking_le n)

/-- The last two codes in the greedy order. -/
def demand18 : Raw := fun k s => held k s - booking 35 k s
def use18 : Raw := fun k s => min (demand18 k s) (byCode 18 k s)
def demand13 : Raw := fun k s => demand18 k s - use18 k s
def use13 : Raw := fun k s => min (demand13 k s) (byCode 13 k s)
def left13 : Raw := fun k s => byCode 13 k s - use13 k s
def left18 : Raw := fun k s => byCode 18 k s - use18 k s
def mixed : Raw := fun k s => min (left13 k s) (left18 k s)
def remaining13 : Raw := fun k s => left13 k s - mixed k s

/-- After removing mixed pairs, the only remaining codes strictly below
13 are the unmatched members of the initial prefix. -/
def paired13 : Raw := aligned (excess 13) remaining13

theorem norm_demand18 : norm demand18 =
    fun k s => norm held k s - actualReady.first k s := by
  unfold demand18
  rw [normalize_sub held (booking 35) (fun _ _ => min_le_right _ _),norm_booking]

theorem norm_use18 : norm use18 = actualReady.use18 := by
  unfold use18
  rw [normalize_min,norm_demand18,norm_byCode]
  rfl

theorem norm_demand13 : norm demand13 =
    fun k s => norm held k s - actualReady.first k s - actualReady.use18 k s := by
  unfold demand13
  rw [normalize_sub demand18 use18 (fun _ _ => min_le_left _ _),
    norm_demand18,norm_use18]

theorem norm_use13 : norm use13 = actualReady.use13 := by
  unfold use13
  rw [normalize_min,norm_demand13,norm_byCode]
  rfl

theorem norm_left13 : norm left13 = actualReady.left13 := by
  unfold left13
  rw [normalize_sub (byCode 13) use13 (fun _ _ => min_le_right _ _),
    norm_byCode,norm_use13]
  rfl

theorem norm_left18 : norm left18 = actualReady.left18 := by
  unfold left18
  rw [normalize_sub (byCode 18) use18 (fun _ _ => min_le_right _ _),
    norm_byCode,norm_use18]
  rfl

theorem norm_mixed : norm mixed = actualReady.mixed := by
  unfold mixed
  rw [normalize_min,norm_left13,norm_left18]
  rfl

theorem forecast_paired13 : Forecast (norm paired13) (623/39375) := by
  have h : Forecast (norm remaining13) (9998/39375 - 8752/39375) := by
    unfold remaining13
    rw [normalize_sub left13 mixed (fun _ _ => min_le_left _ _),
      norm_left13,norm_mixed]
    exact actual_matching.1.sub actual_matching.2.2.1
  have e := forecast_aligned (excess 13) h
  norm_num at e ⊢
  exact e

/-- Even the full initial prefix has limiting mass strictly below the
held quota. The smaller prefixes obey the same inequality. -/
theorem prefix_rate_bound (n : ℕ) : rate15 (indicatorOf (before n)) < 16/21 := by
  have le (j : ℕ) : indicatorOf (before n) j ≤ indicatorOf (before 35) j ∨ 35 ≤ j := by
    by_cases hj : 35 ≤ j
    · exact Or.inr hj
    · left
      unfold indicatorOf before
      simp only [decide_eq_true_eq]
      split_ifs <;> first | norm_num; done | omega
  have u (j : ℕ) (hj : j < 35) :
      indicatorOf (before n) j ≤ indicatorOf (before 35) j :=
    (le j).resolve_right hj.not_ge
  apply lt_of_le_of_lt (b := rate15 (indicatorOf (before 35)))
  · rw [ready_law,ready_law]
    gcongr <;> apply u <;> decide
  · norm_num [ready_law,indicatorOf,before]

theorem forecast_excess (n : ℕ) : Forecast (norm (excess n)) 0 := by
  have h : Forecast (norm (prior n)) (rate15 (indicatorOf (before n))) := by
    rw [norm_prior]
    exact forecast_readyPrice fresh _
  have g := min_raw h forecast_held (prefix_rate_bound n).ne
  rw [min_eq_left (prefix_rate_bound n).le] at g
  have b : Forecast (norm (booking n)) (rate15 (indicatorOf (before n))) := g
  rw [norm_excess]
  simpa only [sub_self] using h.sub b

/-- Price of a list of code counts expressed by its cumulative counts. -/
def sweep (X : ℕ → Raw) (fee : ℕ → ℝ) (n : ℕ) : Count := fun k s =>
  ∑ j ∈ range n, fee j * (norm (X (j+1)) k s - norm (X j) k s)

theorem forecast_excess_fee (fee : ℕ → ℝ) (n : ℕ) :
    Forecast (sweep excess fee n) 0 := by
  induction n with
  | zero =>
    unfold sweep
    simpa [sweep] using (Forecast.const 0)
  | succ n ih =>
    have e := ih.add (((forecast_excess (n+1)).sub (forecast_excess n)).scale (fee n))
    unfold sweep
    simpa only [sweep,sum_range_succ,sub_self,mul_zero,add_zero] using e

theorem sweep_split (fee : ℕ → ℝ) (n : ℕ) (k : ℕ) (s : Sample k) :
    sweep prior fee n k s = sweep booking fee n k s + sweep excess fee n k s := by
  unfold sweep
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [norm_excess,norm_excess]
  ring

theorem sweep_prior (fee : ℕ → ℝ) (n : ℕ) :
    sweep prior fee n = value15 allRows (fun c => if before n c then fee c else 0) := by
  induction n with
  | zero =>
    funext k s
    have z (i : Fin (2^k)) :
        read allRows (fun a b p => if before 0 (code a b p) then fee (code a b p) else 0)
          k i s = 0 := by
      unfold read
      split <;> simp [before]
    simp only [sweep,range_zero,sum_empty,value15,z,mul_zero,sum_const_zero,zero_div]
  | succ n ih =>
    funext k s
    change (∑ j ∈ range (n+1), fee j * (norm (prior (j+1)) k s - norm (prior j) k s)) = _
    rw [sum_range_succ]
    change sweep prior fee n k s + _ = _
    rw [ih,norm_prior,norm_prior]
    simp only [value15,← sub_div,← mul_div_assoc,← add_div,mul_sum,← sum_sub_distrib,
      ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    unfold read
    split
    · ring
    · simp only [indicatorOf,before,decide_eq_true_eq]
      generalize code _ _ _ = c
      by_cases e : c = n
      · subst c
        simp
        split <;> ring
      · have u : c < n+1 ↔ c < n := by omega
        simp only [u]
        ring

theorem split_prior (fee : ℕ → ℝ) (k : ℕ) (s : Sample k) :
    sweep prior fee 35 k s = value15 allRows fee k s -
      fee 13 * actualReady.c13 k s - fee 18 * actualReady.c18 k s := by
  rw [sweep_prior]
  change _ = value15 allRows fee k s -
    fee 13 * value15 allRows (hit 13) k s - fee 18 * value15 allRows (hit 18) k s
  simp only [value15,← mul_div_assoc,← sub_div,mul_sum,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold read
  split
  · ring
  · simp only [before,decide_eq_true_eq,code_lt,true_and,hit]
    generalize code _ _ _ = c
    by_cases h : c = 13
    · subst c
      norm_num
      ring
    · by_cases e : c = 18
      · subst c
        norm_num
        ring
      · simp [h,e]

/-- Each matched ready block contributes the fee for its own code.
The booked prefix counts include the exact choice at the cutoff code. -/
def bookedFee (fee : ℕ → ℝ) : Count := fun k s =>
  sweep booking fee 35 k s + fee 18 * actualReady.use18 k s + fee 13 * actualReady.use13 k s

theorem booked_account (fee : ℕ → ℝ) (k : ℕ) (s : Sample k) :
    bookedFee fee k s = value15 allRows fee k s -
      fee 13 * actualReady.left13 k s - fee 18 * actualReady.left18 k s -
      sweep excess fee 35 k s := by
  have h := split_prior fee k s
  rw [sweep_split] at h
  unfold bookedFee Ready.left13 Ready.left18
  linarith

end Partners
open Partners

/-- Fees of the held matches and the two principal ordinary pair classes.
Mixed pairs consume one copy of each code. Pairing the sorted residual
prefix counts only complete pairs inside the code-13 run. -/
def matchCost (fee : ℕ → ℝ) (p13_18 p13_13 : ℝ) : Count := fun k s =>
  bookedFee fee k s + p13_18 * actualReady.mixed k s + p13_13 * norm paired13 k s

def matchRate (fee : ℕ → ℝ) (p13_18 p13_13 : ℝ) : ℝ :=
  rate15 fee - (9998/39375)*fee 13 - (8752/39375)*fee 18 +
    (8752/39375)*p13_18 + (623/39375)*p13_13

theorem forecast_match (fee : ℕ → ℝ) (p13_18 p13_13 : ℝ) :
    Forecast (matchCost fee p13_18 p13_13) (matchRate fee p13_18 p13_13) := by
  obtain ⟨a,b,c,_⟩ := actual_matching
  have h := (((((forecast_readyPrice fresh fee).sub (a.scale (fee 13))).sub
    (b.scale (fee 18))).sub (forecast_excess_fee fee 35)).add (c.scale p13_18)).add
    (forecast_paired13.scale p13_13)
  convert h using 1
  · funext k s
    rw [matchCost,booked_account]
  · unfold matchRate
    ring

/-- All ordinary pairs omitted from the fee calculation. At sizes with
2^k divisible by 32 the first term is exactly one. -/
def strayPairs : Count := fun k s =>
  norm capHeld k s - norm held k s - actualReady.mixed k s - norm paired13 k s

theorem forecast_strayPairs : Forecast strayPairs 0 := by
  have h := ((forecast_capHeld.sub forecast_held).sub actual_matching.2.2.1).sub
    forecast_paired13
  norm_num at h
  exact h

/-- A uniformly bounded fee per omitted ordinary pair leaves the
limiting result unchanged. -/
theorem tracks_match {X : Count} (fee : ℕ → ℝ) (p13_18 p13_13 : ℝ) {C : ℝ}
    (err : ∀ k s, |X k s - matchCost fee p13_18 p13_13 k s| ≤ C * |strayPairs k s|) :
    Tracks X (matchRate fee p13_18 p13_13) := by
  apply (forecast_match fee p13_18 p13_13).tracks.combine
    (a := 1) (b := C) forecast_strayPairs.tracks
  intro k s
  rw [one_mul,sub_zero,add_comm]
  exact (abs_sub_le _ (matchCost fee p13_18 p13_13 k s) _).trans
    (add_le_add (err k s) le_rfl)

/-! ## Integer conservation checks -/

namespace Partners

theorem prior_mono (k : ℕ) (s : Sample k) : Monotone (fun n => prior n k s) := by
  intro n m h
  unfold prior tally
  apply sum_le_sum
  intro i _
  cases allRows k i s with
  | none => exact le_rfl
  | some r =>
    simp only [before,decide_eq_true_eq]
    split_ifs <;> omega

theorem booking_mono (k : ℕ) (s : Sample k) : Monotone (fun n => booking n k s) :=
  fun _ _ h => min_le_min (prior_mono k s h) le_rfl

theorem starts_empty (k : ℕ) (s : Sample k) : booking 0 k s = 0 := by
  have e : prior 0 k s = 0 := by
    unfold prior tally
    apply sum_eq_zero
    intro i _
    cases allRows k i s <;> simp [before]
  simp [booking,e]

theorem consumed_prefix (n k : ℕ) (s : Sample k) :
    (∑ j ∈ range n, (booking (j+1) k s - booking j k s)) = booking n k s := by
  induction n with
  | zero => simp [starts_empty]
  | succ n ih =>
    rw [sum_range_succ,ih]
    exact Nat.add_sub_of_le (booking_mono k s (Nat.le_succ n))

/-- The ready inventory equals all parent slots less the held groups.
This is an equality on each rank assignment. -/
theorem inventory {k : ℕ} (hk : 5 ≤ k) (s : Sample k) :
    prior 35 k s + byCode 13 k s + byCode 18 k s + held k s = 2 * capHeld k s := by
  have total : actualReady.total k s =
      32 * (((2^k / 16 : ℕ) : ℝ) - held k s) / (2 : ℝ)^k := by
    change (∑ i, 32 * read allRows (atType (fun _ _ => 1)) k i s) / (2:ℝ)^k = _
    rw [← mul_sum,ordinary_total s (by omega)]
  have h : norm (prior 35) k s = actualReady.total k s -
      norm (byCode 13) k s - norm (byCode 18) k s := by
    rw [norm_others,norm_byCode,norm_byCode]
    rfl
  rw [total] at h
  simp only [norm,units,← sub_div] at h
  have h' := (div_left_inj₀ (show (2:ℝ)^k ≠ 0 by positivity)).mp h
  have e : prior 35 k s + byCode 13 k s + byCode 18 k s + held k s = 2^k/16 := by
    exact_mod_cast (show (prior 35 k s : ℝ) + byCode 13 k s + byCode 18 k s + held k s =
      ((2^k/16 : ℕ) : ℝ) by linarith)
  have mul : 2^k / 32 * 32 = 2^k := Nat.div_mul_cancel (pow_dvd_pow 2 hk)
  unfold capHeld
  omega

theorem all_held_matched {k : ℕ} (hk : 5 ≤ k) (s : Sample k) :
    booking 35 k s + use18 k s + use13 k s = held k s := by
  have supply := inventory hk s
  have cap : held k s ≤ capHeld k s := min_le_right _ _
  unfold use13 demand13 use18 demand18 booking
  omega

/-- Residual nonheld blocks after the mixed pairs have been removed. -/
def sortedSize : Raw := fun k s =>
  excess 35 k s + remaining13 k s + (left18 k s - mixed k s)

theorem sorted_size {k : ℕ} (hk : 5 ≤ k) (s : Sample k) :
    sortedSize k s + 2 * (held k s + mixed k s) = 2 * capHeld k s := by
  have all := inventory hk s
  have h := all_held_matched hk s
  have h13 : use13 k s ≤ byCode 13 k s := min_le_right _ _
  have h18 : use18 k s ≤ byCode 18 k s := min_le_right _ _
  have h0 := booking_le 35 k s
  have m13 : mixed k s ≤ left13 k s := min_le_left _ _
  have m18 : mixed k s ≤ left18 k s := min_le_right _ _
  unfold sortedSize excess remaining13
  unfold left13 at m13 ⊢
  unfold left18 at m18 ⊢
  omega

def strayRaw : Raw := fun k s => sortedSize k s / 2 - paired13 k s

theorem count_partition {k : ℕ} (hk : 5 ≤ k) (s : Sample k) :
    held k s + mixed k s + paired13 k s + strayRaw k s = capHeld k s := by
  have h := sorted_size hk s
  have hp : 2 * paired13 k s ≤ remaining13 k s := by unfold paired13 aligned; omega
  have hl : remaining13 k s ≤ sortedSize k s := by unfold sortedSize; omega
  unfold strayRaw
  omega

theorem stray_exact {k : ℕ} (hk : 5 ≤ k) (s : Sample k) :
    strayPairs k s = units k (strayRaw k s) := by
  rw [strayPairs,← norm_mixed]
  unfold norm units
  rw [← count_partition hk s]
  push_cast
  ring

end Partners

theorem forecast_strayRaw : Forecast (norm strayRaw) 0 := by
  refine .step forecast_strayPairs ⟨zeroNoise,0,?_⟩
  filter_upwards [eventually_ge_atTop 5] with k hk
  intro s
  rw [stray_exact hk]
  simp [norm,zeroNoise,Noise.value]

/-- Charge all remaining ordinary pairs individually. The list of charges
can depend on the entire assignment, including how the strays are paired. -/
def withStrays (fee : ℕ → ℝ) (p13_18 p13_13 : ℝ)
    (charge : ∀ k : ℕ, Sample k → ℕ → ℝ) : Count := fun k s =>
  matchCost fee p13_18 p13_13 k s +
    (∑ j ∈ range (strayRaw k s), 32 * charge k s j) / (2:ℝ)^k

theorem tracks_withStrays (fee : ℕ → ℝ) (p13_18 p13_13 : ℝ)
    (charge : ∀ k : ℕ, Sample k → ℕ → ℝ) {C : ℝ}
    (bound : ∀ k s j, j < strayRaw k s → |charge k s j| ≤ C) :
    Tracks (withStrays fee p13_18 p13_13 charge) (matchRate fee p13_18 p13_13) := by
  apply (forecast_match fee p13_18 p13_13).tracks.combine
    (a := 1) (b := C) forecast_strayRaw.tracks
  intro k s
  rw [one_mul,sub_zero,add_comm]
  refine (abs_sub_le _ (matchCost fee p13_18 p13_13 k s) _).trans
    (add_le_add ?_ le_rfl)
  rw [withStrays,add_sub_cancel_left,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^k),
    abs_of_nonneg (show 0 ≤ norm strayRaw k s by unfold norm units; positivity),norm,units,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (abs_sum_le_sum_abs _ _).trans
  have each (j : ℕ) (hj : j ∈ range (strayRaw k s)) :
      |32 * charge k s j| ≤ 32 * C := by
    rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 32)]
    exact mul_le_mul_of_nonneg_left (bound k s j (mem_range.mp hj)) (by norm_num)
  apply (sum_le_sum each).trans_eq
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

end
end HeapBounds.Inventory.Lower.Fifteen.Allocation

#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.forecast_match
#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.tracks_match
#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.Partners.all_held_matched
#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.Partners.count_partition
#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.Partners.stray_exact

#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.tracks_withStrays
