import HeapBounds.Replication

/-! The exact optimum per key converges along all input sizes.
The estimate below also applies at each finite size. No assumption on
the shape of the cost sequence between perfect sizes is needed. -/

namespace HeapBounds
open Filter Topology Repack

theorem optCost_perfect_lower (k : ℕ) :
    sInf {c : ℝ | Achievable c} * 2^k ≤ optCost (2^k-1) + 2*((k:ℝ)+1) :=
  (le_div_iff₀ (by positivity)).mp
    (show sInf {c : ℝ | Achievable c} ≤ adjustedOpt k from
      csInf_le achievable_bddBelow (adjustedOpt_feasible k).achievable)

theorem repeated_lower {n B : ℕ} {t : Tree} {p : Prog}
    (cut : ∀ u : Tree, u.shape = t.shape → u.keys.length = n → Cut u B)
    (ft : Fits n t) (len : t.keys.length = n) (gp : Good n t p) :
    sInf {c : ℝ | Achievable c} * (n+1) ≤ mean n p + B := by
  have cost : 0 ≤ mean n p + (B : ℝ) := by
    unfold mean
    positivity
  by_contra! bad
  obtain ⟨k,_,big⟩ := absorb_at_height (2*((n:ℝ)+1)^2) (sub_pos.mpr bad) 0
  let m := 2^k/(n+1)
  let r := 2^k%(n+1)
  have e : m*(n+1)+r = 2^k := by rw [mul_comm]; exact Nat.div_add_mod _ _
  have mr : m*((n:ℝ)+1) ≤ (2:ℝ)^k := by
    exact_mod_cast (show m*(n+1) ≤ 2^k by omega)
  have rn : (r:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  have bound := (optCost_perfect_lower k).trans (finite_repetition cut ft len gp k m r e)
  have step := mul_le_mul_of_nonneg_right bound (show 0 ≤ (n:ℝ)+1 by positivity)
  have rem := mul_le_mul_of_nonneg_right rn (show 0 ≤ (n:ℝ)+1 by positivity)
  linarith only [big,step,rem,mul_le_mul_of_nonneg_right mr cost,Nat.cast_nonneg (α:=ℝ) k]

/-- Choose the height so even a perfect input has an empty partial row. -/
theorem optCost_lower_at_height (n : ℕ) :
    ∃ h : ℕ, 2^h ≤ n+1 ∧ n+1 < 2^(h+1) ∧
    sInf {c : ℝ | Achievable c} * (n+1) ≤ optCost n + (h+1 : ℝ)*(h+2) := by
  obtain ⟨p,⟨h,t,ht,ft,len,gp⟩,cost,_⟩ := optCost_min n
  have sz := ht.size.2
  rw [len] at sz
  have cut (u : Tree) (eq : u.shape = t.shape) (l : u.keys.length = n) :
      Cut u (cutCost h n) := by
    simpa only [l] using Repack.split (complete_shape ht eq)
  have b := repeated_lower cut ft len gp
  rw [cost] at b
  rcases sz.2.eq_or_lt with full|partialRow
  · refine ⟨h+1,full.ge,?_,?_⟩
    · rw [full]
      exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    · simp [cutCost,overhead,full] at b
      rw [Nat.cast_succ]
      linarith [Nat.cast_nonneg (α:=ℝ) h]
  · refine ⟨h,sz.1,partialRow,?_⟩
    simpa [cutCost,overhead,partialRow.ne] using b

/-- In particular, one can take h = floor(log₂(n+1)), including at a
power of two where a complete shape has two descriptions. -/
theorem optCost_finite_lower {n h : ℕ} (upper : n+1 < 2^(h+1)) :
    sInf {c : ℝ | Achievable c} * (n+1) ≤ optCost n + (h+1 : ℝ)*(h+2) := by
  obtain ⟨j,lo,_,b⟩ := optCost_lower_at_height n
  have jh : (j:ℝ) ≤ h := by
    exact_mod_cast Nat.le_of_lt_succ
      ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lo.trans_lt upper))
  apply b.trans
  gcongr

private theorem cost_absorption (δ : ℝ) (hd : 0 < δ) :
    ∃ D : ℝ, ∀ h : ℕ, ((h:ℝ)+1)*(h+2) ≤ D + δ * 2^h := by
  obtain ⟨j,_,b⟩ := absorb_at_height 2 hd 0
  have fee_le (h : ℕ) (le : j ≤ h) : 2*((h:ℝ)+2) ≤ δ * 2^h := by
    induction le with
    | refl => linarith
    | @step h _ ih =>
      rw [Nat.cast_succ,pow_succ]
      linarith [Nat.cast_nonneg (α:=ℝ) h]
  refine ⟨((j:ℝ)+1)*(j+2),fun h => ?_⟩
  rcases le_total h j with le | le
  · apply le_add_of_le_of_nonneg _ (by positivity)
    gcongr
  induction le with
  | refl => exact le_add_of_nonneg_right (by positivity)
  | @step h le ih =>
    rw [Nat.cast_succ,pow_succ]
    linarith [fee_le h le]

/-- Every coefficient below the infimum already gives a finite lower
bound up to a constant uniform over all input lengths. -/
theorem optCost_linear_lower {b : ℝ} (hb : b < sInf {c : ℝ | Achievable c}) :
    ∃ D : ℝ, ∀ n : ℕ, b*(n+1) ≤ optCost n + D := by
  obtain ⟨D,hd⟩ := cost_absorption _ (sub_pos.mpr hb)
  refine ⟨D,fun n => ?_⟩
  obtain ⟨h,lo,_,bound⟩ := optCost_lower_at_height n
  have lo' : (2:ℝ)^h ≤ (n:ℝ)+1 := by exact_mod_cast lo
  linarith only [bound,hd h,mul_le_mul_of_nonneg_left lo' (sub_pos.mpr hb).le]

/-- The limit along arbitrary sizes agrees with the perfect-size limit. -/
theorem optCost_per_key_limit :
    Tendsto (fun n : ℕ => optCost n / (n:ℝ)) atTop
      (𝓝 (sInf {c : ℝ | Achievable c})) := by
  refine tendsto_order.mpr ⟨?_,fun _ hb => optCost_eventually_lt hb⟩
  intro a ha
  obtain ⟨b,ab,bg⟩ := exists_between ha
  obtain ⟨D,bd⟩ := optCost_linear_lower bg
  have big : ∀ᶠ n : ℕ in atTop, (D-b)/(b-a) < (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [big,eventually_gt_atTop 0] with n hn pos
  apply (lt_div_iff₀ (by positivity : (0:ℝ) < n)).mpr
  linarith only [bd n,(div_lt_iff₀ (sub_pos.mpr ab)).mp hn]

/-- A finite test can use a program on a complete tree of any size.
The floor of log₂(n+1) is expressed by two power inequalities. -/
def FiniteTest (b : ℝ) (n : ℕ) : Prop :=
  ∃ (h : ℕ) (p : Prog), 2^h ≤ n+1 ∧ n+1 < 2^(h+1) ∧ AdmissibleAt n p ∧
    mean n p + (h+1 : ℝ)*(h+2) < b*(n+1)

theorem FiniteTest.sound {b : ℝ} {n : ℕ} (t : FiniteTest b n) :
    sInf {c : ℝ | Achievable c} < b := by
  obtain ⟨h,p,_,hi,g,lt⟩ := t
  exact lt_of_mul_lt_mul_right (lt_of_le_of_lt (optCost_finite_lower hi)
    (lt_of_le_of_lt (add_le_add_left (optCost_le g) _) lt)) (by positivity)

/-- Every sufficiently large input length admits a strict certificate
at any rate above the limiting optimum. -/
theorem finiteTest_eventually {b : ℝ} (hb : sInf {c : ℝ | Achievable c} < b) :
    ∀ᶠ n : ℕ in atTop, FiniteTest b n := by
  obtain ⟨a,ga,ab⟩ := exists_between hb
  let δ := (b-a)/2
  have hδ : 0 < δ := half_pos (sub_pos.mpr ab)
  obtain ⟨D,hd⟩ := cost_absorption _ hδ
  have big : ∀ᶠ n : ℕ in atTop, (D+δ-b)/δ < (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [big,eventually_gt_atTop 0,optCost_eventually_lt ga] with n hn pos upper
  obtain ⟨h,lo,hi,_⟩ := optCost_lower_at_height n
  obtain ⟨p,g,eq,_⟩ := optCost_min n
  have lo' : (2:ℝ)^h ≤ (n:ℝ)+1 := by exact_mod_cast lo
  refine ⟨h,p,lo,hi,g,?_⟩
  rw [eq]
  have large := (div_lt_iff₀ hδ).mp hn
  have small := (hd h).trans (add_le_add_right (mul_le_mul_of_nonneg_left lo' hδ.le) D)
  have cost := (div_lt_iff₀ (by positivity : (0:ℝ) < n)).mp upper
  unfold δ at large small
  linarith only [large,small,cost]

theorem finiteTest_iff (b : ℝ) :
    sInf {c : ℝ | Achievable c} < b ↔ ∃ n, FiniteTest b n :=
  ⟨fun h => (finiteTest_eventually h).exists,fun ⟨_,t⟩ => t.sound⟩

theorem adjustedOpt_inf :
    sInf (Set.range adjustedOpt) = sInf {c : ℝ | Achievable c} := by
  have lower (k : ℕ) : sInf {c : ℝ | Achievable c} ≤ adjustedOpt k :=
    csInf_le achievable_bddBelow (adjustedOpt_feasible k).achievable
  have bd : BddBelow (Set.range adjustedOpt) :=
    ⟨_,by rintro _ ⟨k,rfl⟩; exact lower k⟩
  apply le_antisymm
  · exact le_of_tendsto_of_tendsto tendsto_const_nhds adjustedOpt_limit
      (Eventually.of_forall fun k => csInf_le bd ⟨k,rfl⟩)
  · exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨k,rfl⟩; exact lower k)

end HeapBounds
