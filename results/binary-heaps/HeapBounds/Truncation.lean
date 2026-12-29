import HeapBounds.Certificate

/-! Error bounds for the height-50 rational evaluation.

The sequences here have limiting populations at each *fixed* height.
They need not be the finite-size ledgers of the comparison program.
The interface at the bottom of the file lists the external hypotheses.
In particular it does not assume any interval for a limiting price.
-/

namespace HeapBounds.Truncation
open Filter Topology Finset Pricing
noncomputable section

/-! ### Passing from one-step charges to a limiting price -/

/-- A potential decreasing by at least the absolute one-step charge
bounds the drift on every finite interval. -/
theorem finite_drift {a T : ℕ → ℝ} {K n : ℕ}
    (step : ∀ h ≥ K, |a (h+1) - a h| ≤ T h - T (h+1))
    (hn : K ≤ n) : |a n - a K| ≤ T K - T n := by
  induction hn with
  | refl => simp
  | @step m h ih =>
    exact (abs_sub_le (a (m+1)) (a m) (a K)).trans
      ((add_le_add (step m h) ih).trans (by linarith))

theorem limit_drift {a T : ℕ → ℝ} {K : ℕ} {r : ℝ}
    (lim : Tendsto a atTop (𝓝 r))
    (pos : ∀ n ≥ K, 0 ≤ T n)
    (step : ∀ h ≥ K, |a (h+1) - a h| ≤ T h - T (h+1)) :
    |r - a K| ≤ T K := by
  apply le_of_tendsto (lim.sub_const (a K)).abs
  filter_upwards [eventually_ge_atTop K] with n hn
  exact (finite_drift step hn).trans (sub_le_self _ (pos n hn))

/-- Existence needs no identified limiting value. -/
theorem drift_converges {a T : ℕ → ℝ} {K : ℕ}
    (pos : ∀ n ≥ K, 0 ≤ T n)
    (zero : Tendsto T atTop (𝓝 0))
    (step : ∀ h ≥ K, |a (h+1) - a h| ≤ T h - T (h+1)) :
    ∃ r, Tendsto a atTop (𝓝 r) ∧ |r - a K| ≤ T K := by
  have hc : CauchySeq a := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨m, hm, he⟩ :=
      ((eventually_ge_atTop K).and (zero.eventually_lt_const hε)).exists
    refine ⟨m, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have d := finite_drift (K := m) (fun j hj => step j (hm.trans hj)) hn
    exact d.trans_lt ((sub_le_self _ (pos n (hm.trans hn))).trans_lt he)
  obtain ⟨r, lim⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨r, lim, limit_drift lim pos step⟩

def ordinaryTail (K : ℕ) : ℝ := (2 * ((K:ℝ) + 2) + 252) / 2^(K+1)

def OrdinarySteps (a : ℕ → ℝ) (K : ℕ) : Prop :=
  ∀ h ≥ K, |a (h+1) - a h| ≤ (2 * ((h:ℝ) + 1) + 252) / 2^(h+2)

theorem ordinary_step {a : ℕ → ℝ} {K : ℕ} (h : OrdinarySteps a K) :
    ∀ n ≥ K, |a (n+1) - a n| ≤ ordinaryTail n - ordinaryTail (n+1) := by
  intro n hn
  have eq : ordinaryTail n =
      (2 * ((n:ℝ) + 1) + 252) / 2^(n+2) + ordinaryTail (n+1) := by
    unfold ordinaryTail
    rw [Nat.cast_succ, show (n:ℝ) + 1 + 2 = (n:ℝ) + 3 by ring]
    exact tail_step n 252
  rw [eq, add_sub_cancel_right]
  exact h n hn

theorem ordinary_limit {a : ℕ → ℝ} {K : ℕ} {r : ℝ}
    (lim : Tendsto a atTop (𝓝 r)) (h : OrdinarySteps a K) :
    |r - a K| ≤ ordinaryTail K :=
  limit_drift lim (fun _ _ => by unfold ordinaryTail; positivity) (ordinary_step h)

theorem ordinary_tail_zero : Tendsto ordinaryTail atTop (𝓝 0) := by
  have growth (k : ℕ) (hk : 4 ≤ k) : (k : ℝ)^2 ≤ (2 : ℝ)^k := by
    induction hk with
    | refl => norm_num
    | @step j h ih =>
      have h' : (4 : ℝ) ≤ j := by exact_mod_cast h
      rw [Nat.cast_succ, pow_succ (2 : ℝ) j]
      nlinarith [sq_nonneg ((j : ℝ) - 2)]
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun k => hb.trans_le (by unfold ordinaryTail; positivity)
  · intro ε hε
    filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 33).eventually_lt_const hε,
      eventually_ge_atTop 4] with n hn h4
    have hn' : (4:ℝ) ≤ n := by exact_mod_cast h4
    have pos : (0:ℝ) < n := by linarith
    have he := (div_lt_iff₀ pos).mp hn
    unfold ordinaryTail
    apply (div_lt_iff₀ (by positivity)).mpr
    rw [pow_succ]
    have h₁ := mul_lt_mul_of_pos_right he pos
    have h₂ := mul_le_mul_of_nonneg_left (growth n h4) hε.le
    nlinarith

theorem ordinary_converges {a : ℕ → ℝ} {K : ℕ} (h : OrdinarySteps a K) :
    ∃ r, Tendsto a atTop (𝓝 r) ∧ |r - a K| ≤ ordinaryTail K :=
  drift_converges (fun _ _ => by unfold ordinaryTail; positivity)
    ordinary_tail_zero (ordinary_step h)

def GeometricSteps (a : ℕ → ℝ) (K : ℕ) (C : ℝ) : Prop :=
  ∀ h ≥ K, |a (h+1) - a h| ≤ C / 2^(h+1)

theorem geometric_step {a : ℕ → ℝ} {K : ℕ} {C : ℝ}
    (step : GeometricSteps a K C) :
    ∀ n ≥ K, |a (n+1) - a n| ≤ C / 2^n - C / 2^(n+1) := by
  intro n hn
  apply (step n hn).trans
  rw [pow_succ]
  apply le_of_eq
  field_simp
  ring

theorem geometric_limit {a : ℕ → ℝ} {K : ℕ} {r C : ℝ}
    (lim : Tendsto a atTop (𝓝 r)) (pos : 0 ≤ C)
    (step : GeometricSteps a K C) : |r - a K| ≤ C / 2^K :=
  limit_drift (T := fun i => C / 2^i) lim (fun _ _ => by positivity) (geometric_step step)

theorem geometric_converges {a : ℕ → ℝ} {K : ℕ} {C : ℝ}
    (pos : 0 ≤ C) (step : GeometricSteps a K C) :
    ∃ r, Tendsto a atTop (𝓝 r) ∧ |r - a K| ≤ C / 2^K :=
  drift_converges (T := fun i => C / 2^i) (fun _ _ => by positivity)
    ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).const_div_atTop C)
    (geometric_step step)

/-! ### Finite probability masses and signed prices -/

/-- A simple finite bound usable for the hit event of a new ancestor.
The weights may sum to less than one. -/
theorem weighted_bound {ι : Type} [Fintype ι] {w c : ι → ℝ} {B : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, |c i| ≤ B) :
    |∑ i, w i * c i| ≤ (∑ i, w i) * B := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [abs_mul, abs_of_nonneg (hw i)]
  exact mul_le_mul_of_nonneg_left (hc i) (hw i)

/-- An expectation restricted to hits yields a geometric increment.
The coupling outside the hit event contributes zero. -/
theorem hit_bound {ι : Type} [Fintype ι] {w c : ι → ℝ} {B : ℝ} {k h : ℕ}
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i ≤ (2:ℝ)^k / 2^(h+1))
    (hp : 0 ≤ B) (hc : ∀ i, |c i| ≤ B) :
    |∑ i, w i * c i| ≤ B * 2^k / 2^(h+1) := by
  exact (weighted_bound hw hc).trans
    ((mul_le_mul_of_nonneg_right hm hp).trans (le_of_eq (by ring)))

/-- Pointwise lower mass is preserved by a nonnegative transition,
including flooring its individual contributions. -/
theorem submass_step {ι κ : Type} [Fintype ι] (p q : ι → ℝ)
    (f g : ι → κ → ℝ) (h : ∀ i, q i ≤ p i)
    (hp : ∀ i j, 0 ≤ f i j) (hfloor : ∀ i j, g i j ≤ q i * f i j) (j : κ) :
    ∑ i, g i j ≤ ∑ i, p i * f i j :=
  Finset.sum_le_sum fun i _ => (hfloor i j).trans
    (mul_le_mul_of_nonneg_right (h i) (hp i j))

/-- The finite index includes omitted words, with retained probability zero. -/
structure Grid (lost : ℝ) where
  size : ℕ
  full : Fin size → ℝ
  kept : Fin size → ℝ
  nonneg : ∀ i, 0 ≤ kept i
  lower : ∀ i, kept i ≤ full i
  norm : ∑ i, full i = 1
  deficit : 1 - ∑ i, kept i = lost / 2^112

def Grid.value {d : ℝ} (g : Grid d) (c : Fin g.size → ℝ) : ℝ :=
  ∑ i, g.full i * c i

def Grid.retain {d : ℝ} (g : Grid d) (c : Fin g.size → ℝ) : ℝ :=
  ∑ i, g.kept i * c i

theorem Grid.loss {d : ℝ} (g : Grid d) (c : Fin g.size → ℝ) :
    g.value c - g.retain c = ∑ i, (g.full i - g.kept i) * c i := by
  simp [Grid.value, Grid.retain, sub_mul, Finset.sum_sub_distrib]

theorem Grid.error {d B : ℝ} (g : Grid d) {c : Fin g.size → ℝ}
    (hc : ∀ i, |c i| ≤ B) :
    |g.value c - g.retain c| ≤ d / 2^112 * B := by
  rw [g.loss]
  have e := weighted_bound (w := fun i => g.full i - g.kept i)
    (fun i => sub_nonneg.mpr (g.lower i)) hc
  rw [Finset.sum_sub_distrib, g.norm, g.deficit] at e
  exact e

theorem Grid.oneSided {d B : ℝ} (g : Grid d) {c : Fin g.size → ℝ}
    (hc : ∀ i, c i ∈ Set.Icc 0 B) :
    0 ≤ g.value c - g.retain c ∧ g.value c - g.retain c ≤ d / 2^112 * B := by
  have hp : 0 ≤ g.value c - g.retain c := by
    rw [g.loss]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (g.lower i)) (hc i).1
  refine ⟨hp, ?_⟩
  rw [← abs_of_nonneg hp]
  exact g.error fun i => (abs_of_nonneg (hc i).1).trans_le (hc i).2

/-- Finite signed prefix rearrangement. For visit words, `inc i j` is the
indicator that nonempty prefix j belongs to word i and `delta j` is the
price increment from deleting its last letter. -/
theorem prefix_expansion {ι κ : Type} [Fintype ι] [Fintype κ]
    (w c : ι → ℝ) (c₀ : ℝ) (inc : ι → κ → ℝ) (delta : κ → ℝ)
    (hw : ∑ i, w i = 0)
    (hc : ∀ i, c i = c₀ + ∑ j, inc i j * delta j) :
    ∑ i, w i * c i = ∑ j, (∑ i, w i * inc i j) * delta j := by
  simp_rw [hc, mul_add, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw, zero_mul, zero_add, Finset.sum_comm]
  simp_rw [Finset.sum_mul]

/-- The cost of adding a visit includes the change in completion. -/
theorem prefix_charge {visit before after : ℝ}
    (v : visit ∈ Set.Icc (0:ℝ) 22) (b : before ∈ Set.Icc (0:ℝ) 252)
    (a : after ∈ Set.Icc (0:ℝ) 252) :
    |visit + after - before| ≤ 274 := by
  rw [abs_sub_le_iff]
  constructor <;> linarith [v.1,v.2,b.1,b.2,a.1,a.2]

/-- Coefficients include the population multipliers. The cap records the
sum of absolute omitted coefficients in units of 10^(-28). -/
structure Omitted (cap : ℝ) where
  size : ℕ
  weight : Fin size → ℝ
  delta : Fin size → ℝ
  charge : ∀ i, |delta i| ≤ 274
  variation : ∑ i, |weight i| ≤ cap / 10^28

def Omitted.value {P : ℝ} (o : Omitted P) : ℝ := ∑ i, o.weight i * o.delta i

theorem Omitted.error {P : ℝ} (o : Omitted P) :
    |o.value| ≤ P / 10^28 * 274 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right o.variation (by norm_num : (0:ℝ) ≤ 274)))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (o.charge i) (abs_nonneg _)

/-! ### The specific height cutoff and row parameters -/

def massR : ℝ := 7665583772318691064917
def mass5 : ℝ := 19332856664213846490325
def mass6 : ℝ := 15870668322334096112750
def mass7 : ℝ := 9598981455230931084015
def mass8 : ℝ := 8993434995845859352777

/-- The additive constant contains the initial formation and ordinary
charges above height five. Its value cancels from the missing-mass error. -/
structure Base (r : ℝ) where
  seq : ℕ → ℝ
  limit : Tendsto seq atTop (𝓝 r)
  step : OrdinarySteps seq 50
  grid : Grid massR
  price : Fin grid.size → ℝ
  bound : ∀ i, price i ∈ Set.Icc 0 (252 + 45 * 22)
  fixed : ℝ
  cut : seq 50 = fixed + grid.value price / 64

def Base.center {r : ℝ} (e : Base r) : ℝ := e.fixed + e.grid.retain e.price / 64

def baseExtra : ℝ := massR / 2^112 * (252 + 45 * 22) / 64

theorem Base.error {r : ℝ} (e : Base r) :
    e.center - ordinaryTail 50 ≤ r ∧ r ≤ e.center + (ordinaryTail 50 + baseExtra) := by
  obtain ⟨l,u⟩ := abs_le.mp (ordinary_limit e.limit e.step)
  rw [e.cut] at l u
  have h := e.grid.oneSided e.bound
  unfold Base.center baseExtra
  constructor <;> linarith only [l,u,h.1,h.2]

def visitBound (k : ℕ) : ℕ := 22 + 2 * (k - 5)
def finishBound (k : ℕ) : ℕ := 4 * (2^(k+1) - 1)

/-- The switch s is zero at formation and one for a first visit. -/
def wordBound (k s : ℕ) : ℝ :=
  1 + (finishBound k : ℝ) + ((51-k-s : ℕ) : ℝ) * visitBound k

def hitCharge (k s : ℕ) (scale : ℝ) : ℝ :=
  scale * (2 * ((visitBound k : ℝ) + finishBound k + s)) * 2^k

def radius (k s : ℕ) (scale d cap : ℝ) : ℝ :=
  hitCharge k s scale / 2^50 + scale * (d / 2^112 * wordBound k s) +
    cap / 10^28 * 274

/-- One correction in per-key units. The word price is conditional on
eligibility. The factor `scale` includes the input frequency and any
filter probabilities. The omitted terms are already in per-key units. -/
structure Change (r : ℝ) (k s : ℕ) (scale d cap : ℝ) where
  seq : ℕ → ℝ
  limit : Tendsto seq atTop (𝓝 r)
  step : GeometricSteps seq 50 (hitCharge k s scale)
  grid : Grid d
  price : Fin grid.size → ℝ
  bound : ∀ i, |price i| ≤ wordBound k s
  cut : seq 50 = scale * grid.value price
  omitted : Omitted cap

def Change.center {r : ℝ} {k s : ℕ} {scale d cap : ℝ}
    (e : Change r k s scale d cap) : ℝ :=
  scale * e.grid.retain e.price - e.omitted.value

theorem Change.error {r : ℝ} {k s : ℕ} {scale d cap : ℝ}
    (e : Change r k s scale d cap) (pos : 0 ≤ scale) :
    |r - e.center| ≤ radius k s scale d cap := by
  have hc : 0 ≤ hitCharge k s scale := by unfold hitCharge; positivity
  have h := geometric_limit e.limit hc e.step
  have h₁ : |e.seq 50 - scale * e.grid.retain e.price| ≤
      scale * (d / 2^112 * wordBound k s) := by
    rw [e.cut, ← mul_sub, abs_mul, abs_of_nonneg pos]
    exact mul_le_mul_of_nonneg_left (e.grid.error e.bound) pos
  refine (abs_sub_le r (scale * e.grid.retain e.price) e.center).trans (add_le_add ?_ ?_)
  · exact (abs_sub_le r (e.seq 50) _).trans (add_le_add h h₁)
  · rw [Change.center, sub_sub_cancel]
    exact e.omitted.error

/-- The retained central value can be of either sign. -/
def CenterCheck (A c : ℝ) : Prop := A ≤ 10^19 * c ∧ 10^19 * c < A+1

theorem row_of_allowances {r c a em ep l u : ℝ} (ha : CenterCheck a c)
    (h : c-l ≤ r ∧ r ≤ c+u) (hl : 10^19 * l ≤ em) (hu : 10^19 * u ≤ ep) :
    Row r a em ep := by
  constructor <;> linarith only [ha.1, ha.2, h.1, h.2, hl, hu]

theorem row_of_radius {r c a e B : ℝ} (ha : CenterCheck a c) (h : |r-c| ≤ e)
    (he : 10^19 * e ≤ B) : Row r a B B := by
  obtain ⟨l,u⟩ := abs_le.mp h
  exact row_of_allowances ha (by constructor <;> linarith only [l,u]) he he

theorem add_three {r₁ r₂ r₃ c₁ c₂ c₃ e₁ e₂ e₃ : ℝ} (h₁ : |r₁-c₁| ≤ e₁)
    (h₂ : |r₂-c₂| ≤ e₂) (h₃ : |r₃-c₃| ≤ e₃) :
    |r₁+r₂+r₃-(c₁+c₂+c₃)| ≤ e₁+e₂+e₃ := by
  rw [abs_le] at *
  constructor <;> linarith

/-! ### Evaluation of the numerical allowances

The threshold for prefixes is applied before weighting a population.  The
six variation caps below are integer ceilings of the sums of absolute
omitted coefficients *after* weighting, multiplied by 10^28.  These
finite input checks are distinct from the resulting price allowances.
-/

def scale5 : ℝ := (5277102221 / 1482773748750) / 64
def scale6 : ℝ := v*(126/127)/63/2/128
def scale7 : ℝ := w6*(254/255)/127/2/256
def scale8 : ℝ := w7*(510/511)/255/2/512

/-- Conditional first-visit filter at height six, evaluated on the
three admitted class pairs (0,0), (0,1), (1,1). -/
def accept6 : ℝ :=
  let l₀ : ℝ := 4948879257710299/6534914496743424
  let l₁ : ℝ := 1338738927314375/6534914496743424
  let r₀ : ℝ := 135655896545568499/313675895843684352
  let r₁ : ℝ := 100268871614816837/313675895843684352
  l₀*r₀ + l₀*r₁ + l₁*r₁

theorem accept6_exact : accept6 =
    1301797033157684841537750837907339/2049845159027873211124861787701248 := by
  norm_num [accept6]

theorem ordinary_allowances : 10^19 * ordinaryTail 50 ≤ 1580958 ∧
    10^19 * (ordinaryTail 50 + baseExtra) ≤ 288082749 := by
  norm_num [ordinaryTail,baseExtra,massR]

theorem five_allowance : 10^19 * radius 5 1 scale5 mass5 0 ≤ 2582336 := by
  norm_num [radius, hitCharge, wordBound, finishBound, visitBound, scale5, mass5]

set_option maxHeartbeats 1500000 in
theorem formation_allowance :
    10^19 * (radius 6 0 (y/128) mass6 5891436697810 +
      radius 7 0 (q7/256) mass7 598146373070 +
      radius 8 0 (q8/512) mass8 1712647772979) ≤ 8905734 := by
  norm_num [radius, hitCharge, wordBound, finishBound, visitBound, mass6,mass7,mass8,
    q7,q8,w6,v,t,x,y,z]

set_option maxHeartbeats 1500000 in
theorem first_allowance :
    10^19 * (radius 6 1 (scale6*accept6) mass6 1410958453623 +
      radius 7 1 scale7 mass7 415861237657 +
      radius 8 1 scale8 mass8 406419264455) ≤ 3206903 := by
  norm_num [radius, hitCharge, wordBound, finishBound, visitBound, mass6,mass7,mass8,
    accept6_exact,scale6,scale7,scale8,w7,w6,v,t,x,z]

/-- Finite word and prefix checks, separately identified ideal limits
and their one-step charges. The four floor checks concern only retained,
finite centers. The terms in `Pricing.firsts` already incorporate the
filter probability at height six. -/
structure Evidence (b a : ℝ) (p : Prices) where
  ordinary : Base b
  firstFive : Change a 5 1 scale5 mass5 0
  g6 : Change (y/128*p.guard6) 6 0 (y/128) mass6 5891436697810
  g7 : Change (q7/256*p.guard7) 7 0 (q7/256) mass7 598146373070
  g8 : Change (q8/512*p.guard8) 8 0 (q8/512) mass8 1712647772979
  j6 : Change (scale6*p.first6) 6 1 (scale6*accept6) mass6 1410958453623
  j7 : Change (scale7*p.first7) 7 1 scale7 mass7 415861237657
  j8 : Change (scale8*p.first8) 8 1 scale8 mass8 406419264455
  floorR : CenterCheck 15190252181447340969 ordinary.center
  floor5 : CenterCheck (-77245532640542) firstFive.center
  floorG : CenterCheck (-278747881121914) (g6.center + g7.center + g8.center)
  floorJ : CenterCheck (-133128891154529) (j6.center + j7.center + j8.center)

theorem Evidence.rows {b a : ℝ} {p : Prices} (h : Evidence b a p) :
    Rows b a (guards p) (firsts p) := by
  have hy := supply.1
  have hv := supply.2.2.1
  have h7 := supply.2.2.2.1
  have h8 := supply.2.2.2.2.1
  have hw : 0 < w6 := by unfold w6; positivity
  have hw' : 0 < w7 := by unfold w7; positivity
  have h6 : 0 < accept6 := by rw [accept6_exact]; positivity
  constructor
  · exact row_of_allowances h.floorR h.ordinary.error ordinary_allowances.1 ordinary_allowances.2
  · exact row_of_radius h.floor5 (h.firstFive.error (by unfold scale5; positivity)) five_allowance
  · exact row_of_radius h.floorG (add_three (h.g6.error (by positivity))
      (h.g7.error (by positivity)) (h.g8.error (by positivity))) formation_allowance
  · exact row_of_radius h.floorJ (add_three (h.j6.error (by unfold scale6; positivity))
      (h.j7.error (by unfold scale7; positivity))
      (h.j8.error (by unfold scale8; positivity))) first_allowance

theorem Evidence.enclose {b a : ℝ} {p : Prices} (h : Evidence b a p) :
    b + a + guards p + firsts p ∈
      Set.Icc (1.518976305912613:ℝ) 1.518976305944523 :=
  h.rows.enclose

end
end HeapBounds.Truncation

#print axioms HeapBounds.Truncation.ordinary_converges
#print axioms HeapBounds.Truncation.geometric_converges
#print axioms HeapBounds.Truncation.Evidence.rows
#print axioms HeapBounds.Truncation.Evidence.enclose
