import HeapBounds.Census

/-! # Ordinary construction through the ready fifteens

All charges are scaled per 31-key group. The first root comparison of
each pair of sevens is paid separately, including for held pairs. The
additional charge below applies only to ordinary nonheld fills.
-/

namespace HeapBounds.Inventory.Lower.Fifteen.Allocation
open HeapBounds.Seven Filter Finset
noncomputable section

/-- Any statistic of the ready code with values in [0,1] has the
predicted limiting average, with crossing pairs included in the count. -/
theorem forecast_readyTest (fresh : Fresh rows) {Z : ℕ → ℝ} (hz : UnitTest Z) :
    Forecast (value15 allRows Z) (rate15 Z) :=
  forecast_ready15 Z (update rows census fresh Z hz _ 128 (extra hz))

theorem forecast_readyCode (fresh : Fresh rows) (j : ℕ) :
    Forecast (value15 allRows (hit j)) (rate15 (hit j)) :=
  forecast_readyTest fresh (hit_unit j)

/-- The full limiting law, in integer units of 1/315000 per 31-key group.
In particular this gives zero limiting mass to all omitted codes. -/
theorem ready_law (Z : ℕ → ℝ) :
    rate15 Z =
      (4004*Z 0 + 3996*Z 1 + 16016*Z 2 + 43988*Z 3 + 7992*Z 4 +
       4000*Z 6 + 28004*Z 8 + 16000*Z 9 + 79984*Z 13 + 88008*Z 18 +
       56008*Z 19 + 16000*Z 24 + 2002*Z 25 + 9998*Z 28 + 1998*Z 30 +
       2000*Z 31 + 6002*Z 33 + 4000*Z 34) / 315000 := by
  norm_num [rate15,pairRate,orientedRate,slotRate,uCode,dCode]
  ring

/-- The comparison against the higher leaf is always needed. A win there
requires the triple-root test. A second win reaches the seven-root test. -/
def riseCharge : Rise → ℕ
  | .seven | .three => 3
  | .leaf => 2
  | .none => 1

def branchCharge (a : Marks) (first : Bool) (e : Rise) : ℕ :=
  (!a.directed).toNat + (!(if first then a.fst else a.snd)).toNat + riseCharge e

def pathCharge (a b : Marks) (p : Path) : ℕ :=
  branchCharge (if p.left then a else b) p.first p.rise

/-- The seven-key routine includes four tests constructing its triples
and one comparing them. Remove those five, expose the direction if needed
and add the ascent test against the seven root on a triple-root win. -/
def descendCharge (x : ℕ) (w : Block) : ℕ :=
  let first := w.known || decide (w.first.root > w.other.root)
  let a := if first then w.first else w.other
  let b := if first then w.other else w.first
  let t := descend x a b
  (!w.known).toNat + (t.comparisons - 5) + t.known.toNat

private theorem branch_descend (x root : ℕ) (d : Bool) (a b : Triple) :
    (!d).toNat + (!a.known).toNat + riseCharge (ascent x root a) =
      (!d).toNat + ((descend x a b).comparisons - 5) + (descend x a b).known.toNat := by
  unfold ascent descend
  dsimp only
  split_ifs <;> simp only [riseCharge,Bool.toNat_true,Bool.toNat_false] <;> omega

theorem observed_charge (x : ℕ) (a b : Block) :
    pathCharge (marks a) (marks b) (observe x a b) =
      if a.root > b.root then descendCharge x a else descendCharge x b := by
  by_cases h : a.root > b.root
  · simp only [observe,pathCharge,decide_eq_true h,ite_true,branchCharge,marks,descendCharge]
    split <;> exact branch_descend _ _ _ _ _
  · simp only [observe,pathCharge,decide_eq_false h,Bool.false_eq_true,ite_false,
      ite_eq_right h,branchCharge,marks,descendCharge]
    split <;> exact branch_descend _ _ _ _ _

def feeTest : Test := fun a b p => pathCharge a b p

def readyCost : Count := fun k s =>
  (∑ i, 32 * read allRows feeTest k i s) / (2:ℝ)^k

/-- Average charge given the type of the winning seven. -/
def winnerFee (i : ℕ) : ℝ :=
  if i < 2 then 5/3 else if i = 2 then 11/3 else if i = 3 then 19/6 else 8/3

def pairFee (i j : ℕ) : ℝ := (winnerFee i + winnerFee j) / 2

/-- The first triple in a directed seven already has a known leaf order. -/
def Honest (a : Marks) : Prop := a.directed = true → a.fst = true

theorem seven_honest {k : ℕ} (s : Sample k) (i : Fin (2^k)) :
    Honest (marks (seven s i)) := by
  by_cases hi : i.val < 2^k/8
  · have h := (inputs_sound _ (array_mem (compress (block k i hi) s))).1
    rw [seven,dite_eq_left hi]
    exact fun u => (h.2.2.2.2 u).2
  · rw [seven,dite_eq_right hi]
    exact fun u => Bool.noConfusion u

theorem branch_law (a : Marks) (h : Honest a) :
    direction a (fun q => climb (fun e => (branchCharge a q e : ℝ))) =
      winnerFee a.index := by
  rcases a with ⟨d,f,g⟩
  cases d <;> cases f <;> cases g <;>
    simp [Honest] at h
  all_goals norm_num [direction,climb_law,branchCharge,riseCharge,winnerFee,Marks.index]

theorem fee_law (a b : Marks) (ha : Honest a) (hb : Honest b) :
    trial a b (feeTest a b) = pairFee a.index b.index := by
  simp only [trial,feeTest,pathCharge,ite_true,Bool.false_eq_true,ite_false,
    branch_law a ha,branch_law b hb,pairFee]

theorem fee_bounds (a b : Marks) (p : Path) : 0 ≤ feeTest a b p ∧ feeTest a b p ≤ 5 := by
  have u (x : Bool) : x.toNat ≤ 1 := by cases x <;> decide
  have v : riseCharge p.rise ≤ 3 := by cases p.rise <;> decide
  let w := if p.left then a else b
  refine ⟨Nat.cast_nonneg _,?_⟩
  have t : pathCharge a b p ≤ 5 :=
    (Nat.add_le_add (Nat.add_le_add (u (!w.directed))
      (u (!(if p.first then w.fst else w.snd)))) v)
  unfold feeTest
  exact_mod_cast t

theorem pairFee_bounds (i j : ℕ) : 0 ≤ pairFee i j ∧ pairFee i j ≤ 5 := by
  have q (i : ℕ) : 0 ≤ winnerFee i ∧ winnerFee i ≤ 5 := by
    unfold winnerFee
    split_ifs <;> norm_num
  have hi := q i
  have hj := q j
  unfold pairFee
  constructor <;> linarith

def feePrediction : Count := fun k s =>
  pairFee 0 3 * norm take03 k s +
  pairFee 0 0 * norm (same 0) k s +
  pairFee 1 1 * norm (same 1) k s +
  pairFee 2 2 * norm (fun k s => same 2 k s - held k s) k s +
  pairFee 3 3 * norm (same 3) k s +
  pairFee 4 4 * norm (same 4) k s

theorem forecast_feePrediction : Forecast feePrediction (214/63) := by
  obtain ⟨a,b,c,_,e,f⟩ := forecast_pairs
  have h := (((((a.scale (pairFee 0 3)).add (b.scale (pairFee 0 0))).add
    (c.scale (pairFee 1 1))).add (forecast_spill.scale (pairFee 2 2))).add
    (e.scale (pairFee 3 3))).add (f.scale (pairFee 4 4))
  unfold feePrediction
  convert h using 1
  norm_num [pairFee,winnerFee]

theorem feePrediction_eq {k : ℕ} (hk : 4 ≤ k) (s : Sample k) :
    (∑ i, 32 * read rows (atType pairFee) k i s) / (2 : ℝ)^k = feePrediction k s := by
  rw [← mul_sum,sum_counts s hk]
  unfold feePrediction norm units
  ring

def feeError : Test := fun a b p =>
  32 * (feeTest a b p - pairFee a.index b.index)

private theorem shift (a b : Marks) (f : Path → ℝ) (z : ℝ) :
    trial a b (fun p => 32 * (f p - z)) = 32 * (trial a b f - z) := by
  simp only [trial,direction,climb_law]
  split_ifs <;> ring

theorem feeError_zero {k : ℕ} (s : Sample k) (i : Fin (2^k)) :
    read rows (resample feeError) k i s = 0 := by
  by_cases hi : selected s i.val
  · simp only [read,rows,ite_eq_left hi,row,resample]
    unfold feeError
    rw [shift,fee_law _ _ (seven_honest _ _) (seven_honest _ _),sub_self,mul_zero]
  · simp only [read,rows,ite_eq_right hi]

def feeNoise (fresh : Fresh rows) : Noise where
  term := read rows feeError
  bound := 160
  bounded := by
    intro k i s
    unfold read
    split
    · norm_num
    · rename_i r _
      rw [feeError,abs_le]
      have h := fee_bounds (marks r.a) (marks r.b) (observe r.x r.a r.b)
      have b := pairFee_bounds (marks r.a).index (marks r.b).index
      constructor <;> linarith
  off := by
    intro k i j ne
    unfold avg
    rw [fresh.1 k i j ne]
    simp [feeError_zero]
  centered k i := by
    unfold avg
    rw [fresh.2]
    simp [feeError_zero]

theorem reconcile_fee (fresh : Fresh rows) {k : ℕ} (hk : 4 ≤ k) (s : Sample k) :
    (∑ i, 32 * read rows feeTest k i s) / (2 : ℝ)^k =
      feePrediction k s + (feeNoise fresh).value k s := by
  rw [← feePrediction_eq hk,Noise.value,← add_div,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [feeNoise,read]
  split
  · ring
  · simp only [feeError,atType]
    ring

/-- Each crossing pair costs at most five additional comparisons. -/
theorem extra_fee {k : ℕ} (hk : 4 ≤ k) (s : Sample k) :
    |readyCost k s - (∑ i, 32 * read rows feeTest k i s) / (2 : ℝ)^k| ≤
      640 / (2:ℝ)^k := by
  let g := atType (fun _ _ => 1)
  have step (i : Fin (2^k)) :
      |32 * read allRows feeTest k i s - 32 * read rows feeTest k i s| ≤
        160 * (read allRows g k i s - read rows g k i s) := by
    by_cases a : selected s i.val
    · have b := selected_ordinary s hk a
      simp [read,rows,allRows,ite_eq_left a,ite_eq_left b]
    · by_cases b : ordinary s i.val
      · simp only [read,rows,allRows,ite_eq_left b,ite_eq_right a,g,atType,
          mul_zero,sub_zero]
        have z := fee_bounds (marks (row s i.val).a) (marks (row s i.val).b)
          (observe (row s i.val).x (row s i.val).a (row s i.val).b)
        exact abs_le.mpr (by constructor <;> linarith)
      · simp [read,rows,allRows,a,b]
  rw [readyCost,← sub_div,abs_div,abs_of_pos (show (0:ℝ) < 2^k by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s := univ) (fun i _ => step i)).trans
  rw [← mul_sum,sum_sub_distrib]
  unfold g
  rw [ordinary_total s hk,sum_counts s hk]
  have he : held k s ≤ same 2 k s := min_le_left _ _
  rw [Nat.cast_sub he]
  have hcross : ((2^k / 16 : ℕ) : ℝ) ≤
      (take03 k s : ℝ) + same 0 k s + same 1 k s + same 2 k s + same 3 k s +
      same 4 k s + 4 := by exact_mod_cast (crossing_bound s).2
  linarith

theorem forecast_readyCost (fresh : Fresh rows) : Forecast readyCost (214/63) := by
  refine .step forecast_feePrediction ⟨feeNoise fresh,640,?_⟩
  filter_upwards [eventually_ge_atTop 4] with k hk
  intro s
  rw [← reconcile_fee fresh hk]
  exact extra_fee hk s

/-! ## Seven-key costs and the two root tests -/

def sevenCost : Count := fun k s =>
  (∑ i : Fin (2^k), if h : i.val < 2^k/8 then
    32 * (localCost (compress (block k i h) s) : ℝ) else 0) / (2 : ℝ)^k

private def sevenError (τ : Ranks 7) : ℝ := 32 * ((localCost τ : ℝ) - 149/21)

private theorem sevenError_zero : ∑ τ, sevenError τ = 0 := by
  unfold sevenError
  rw [← mul_sum,sum_sub_distrib,← Nat.cast_sum,localCost_sum,sum_const,card_univ,
    rank_card,nsmul_eq_mul]
  norm_num

private theorem sevenError_bound (τ : Ranks 7) : |sevenError τ| ≤ 256 := by
  have d (x : ℕ) (w b : Triple) : (descend x w b).comparisons ≤ 8 := by
    have u : (!w.known).toNat ≤ 1 := by cases w.known <;> decide
    unfold descend
    dsimp only
    split_ifs <;> dsimp only <;> omega
  have h : localCost τ ≤ 8 := by
    unfold localCost build
    split
    · dsimp only
      split <;> exact d _ _ _
    · decide
  have h' : (localCost τ : ℝ) ≤ 8 := by exact_mod_cast h
  rw [sevenError,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (localCost τ)]

private def sevenNoise : Noise where
  term k i s := if h : i.val < 2^k/8 then
    sevenError (compress (block k i h) s) else 0
  bound := 256
  bounded := by
    intro k i s
    split
    · exact sevenError_bound _
    · norm_num
  centered k i := by
    by_cases hi : i.val < 2^k / 8
    · simp only [dite_eq_left hi]
      exact centeredBlock _ _ sevenError_zero
    · simp [hi,avg_const]
  off := by
    intro k i j ne
    by_cases hi : i.val < 2^k/8
    · by_cases hj : j.val < 2^k/8
      · simp only [dite_eq_left hi,dite_eq_left hj,avg]
        rw [disjoint_cross _ _ (block_disjoint hi hj ne) _ _ sevenError_zero]
        simp
      · simp [hj,avg]
    · simp [hi,avg]

theorem forecast_sevenCost : Forecast sevenCost (4 * (149/21)) := by
  refine .step (.const _) ⟨sevenNoise,0,?_⟩
  filter_upwards [eventually_ge_atTop 3] with k hk
  intro s
  have eq (i : Fin (2^k)) :
      (if h : i.val < 2^k/8 then 32 * (localCost (compress (block k i h) s) : ℝ) else 0) =
      (if i.val < 2^k/8 then 32 * (149/21 : ℝ) else 0) + sevenNoise.term k i s := by
    by_cases hi : i.val < 2^k/8 <;> simp [sevenNoise,hi,sevenError]
    ring
  have e : sevenCost k s = 4 * (149/21) + sevenNoise.value k s := by
    simp only [sevenCost,eq,sum_add_distrib,active_sum k hk,add_div,Noise.value]
    rw [mul_div_cancel_left₀ _ (by positivity)]
  simp [e]

def rootCost : Count := fun k _ => units k (2^k/16)

theorem forecast_rootCost : Forecast rootCost 2 := by
  refine .step (.const _) ⟨zeroNoise,0,?_⟩
  filter_upwards [eventually_ge_atTop 4] with k hk
  intro s
  have count : (2^k / 16 : ℕ) * 16 = 2^k := Nat.div_mul_cancel (pow_dvd_pow 2 hk)
  have c : (↑(2^k / 16 : ℕ) : ℝ) * 16 = (2:ℝ)^k := by exact_mod_cast count
  have e : rootCost k s = 2 := by
    rw [rootCost,units,div_eq_iff (by positivity)]
    linarith
  simp [e,Noise.value,zeroNoise]

/-- Total before matching the held pairs to ready partners. -/
def readyBase : Count := fun k s => sevenCost k s + rootCost k s + readyCost k s

theorem forecast_readyBase (fresh : Fresh rows) : Forecast readyBase (304/9) := by
  have e := (forecast_sevenCost.add forecast_rootCost).add (forecast_readyCost fresh)
  norm_num at e
  exact e

/-! ## Arbitrary continuation prices on the ready partners

A fixed price for each code may exceed one and can have either sign.
Finite linear combinations of the indicator forecasts therefore suffice. -/

theorem code_lt (a b : Marks) (p : Path) : code a b p < 35 := by
  have idx (w : Marks) : w.index ≤ 4 := by
    rcases w with ⟨d,f,g⟩
    cases d <;> cases f <;> cases g <;> decide
  have oth (w : Marks) (q : Bool) : other w q ≤ 1 := by
    unfold other
    split
    · cases w.snd <;> decide
    · cases w.fst <;> decide
  have recBound (d j : ℕ) (hd : d ≤ 1) (hj : j ≤ 4) (r : Rise) : record d j r < 35 := by
    cases r <;> simp only [record,newSeven,uCode,dCode] <;> omega
  exact recBound _ _ (oth _ _) (idx _) _

private theorem price_add (F G : ℕ → ℝ) (z : ℝ) :
    value15 allRows (fun j => F j + z * G j) =
      (fun k s => value15 allRows F k s + z * value15 allRows G k s) := by
  funext k s
  rw [value15,value15,value15,← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold read
  split <;> ring

private theorem rate_add (F G : ℕ → ℝ) (z : ℝ) :
    rate15 (fun j => F j + z * G j) = rate15 F + z * rate15 G := by
  rw [ready_law,ready_law F,ready_law G]
  ring

private def cut (Z : ℕ → ℝ) (m j : ℕ) : ℝ := if j < m then Z j else 0

theorem forecast_readyPrice (fresh : Fresh rows) (Z : ℕ → ℝ) :
    Forecast (value15 allRows Z) (rate15 Z) := by
  have trunc (m : ℕ) : Forecast (value15 allRows (cut Z m)) (rate15 (cut Z m)) := by
    induction m with
    | zero => exact forecast_readyTest fresh (by simp [UnitTest,cut])
    | succ m ih =>
      have eq : cut Z (m+1) = fun j => cut Z m j + Z m * hit m j := by
        funext j
        rcases lt_trichotomy j m with lt|eq|gt
        · simp [cut,hit,lt,lt.ne,lt.trans (Nat.lt_succ_self _)]
        · subst j
          simp [cut,hit]
        · simp [cut,hit,gt.ne',gt.not_ge,gt.not_gt]
      rw [eq,price_add,rate_add]
      exact ih.add ((forecast_readyCode fresh m).scale _)
  have rate : rate15 (cut Z 35) = rate15 Z := by
    rw [ready_law,ready_law Z]
    norm_num [cut]
  have val : value15 allRows (cut Z 35) = value15 allRows Z := by
    funext k s
    rw [value15,value15]
    congr 1
    apply sum_congr rfl
    intro i _
    unfold read
    split
    · rfl
    · exact congrArg (fun r : ℝ => 32 * r) (ite_eq_left (code_lt _ _ _))
  rw [← val,← rate]
  exact trunc 35

end
end HeapBounds.Inventory.Lower.Fifteen.Allocation

#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.observed_charge
#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.ready_law
#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.forecast_readyCost
#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.forecast_readyBase
#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.forecast_readyCode
#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.forecast_readyPrice
