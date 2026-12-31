import HeapBounds.SiftFinite
import HeapBounds.ShortGrid

/-! The abstract block transfer needs no estimate on the finite
inventory error. The two explicit sizes at the end are conditional
on the respective accounting inequalities in the supplement. -/
namespace HeapBounds.SparseBudget
open HeapBounds.Tree Finset Truncation Truncation.Concrete Truncation.Concrete.Boundary
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
set_option Elab.async false

def AllSizes (k : ℕ) (c : ℝ) : Prop :=
  ∀ n : ℕ, ∃ (h : ℕ) (t : Tree) (q : Prog), Complete h t ∧ Fits n t ∧
    t.keys.length = n ∧ Good n t q ∧ mean n q ≤ c*n+2^k

private theorem reuse {k : ℕ} {s : Tree} {p : Prog} {c : ℝ} (hc : 3/2 ≤ c)
    (hs : Perfect k s) (fs : Fits s.keys.length s) (g : Good s.keys.length s p)
    (hm : mean s.keys.length p+2*((k:ℝ)+1) ≤ c*2^k) : AllSizes k c := by
  have fee : (Sift.reserve k:ℝ) ≤ 2*((k:ℝ)+1) := by exact_mod_cast Sift.reserve_le k
  exact Sift.reuse hc hs fs g (by linarith only [hm,fee])

open Inventory Inventory.Lower.Sorting Inventory.Pairing ConcreteRun Filter

set_option linter.concreteInstances false in
/-- For each sufficiently large number of levels the actual program
    meets the block test. The same witness gives the stated finite-size
    allowance. No quantitative inventory estimate enters this theorem. -/
theorem eventual [LinearOrder Lower.Sorting.State] [LinearOrder layer5.S]
    [LinearOrder layer6.S] [LinearOrder layer7.S] {c : ℝ} (hc : coefficient < c) :
    ∀ᶠ k : ℕ in atTop, (∃ (s : Tree) (p : Prog), Perfect k s ∧ Fits s.keys.length s ∧
      Good s.keys.length s p ∧ mean s.keys.length p = (book k).f8*(2:ℝ)^k ∧
      mean s.keys.length p+2*((k:ℝ)+1) < c*2^k) ∧ AllSizes k c := by
  filter_upwards [ShortGrid.blocks hc] with k h
  refine ⟨h,?_⟩
  obtain ⟨s,p,hs,fs,g,_,hm⟩ := h
  exact reuse (by linarith only [coefficient_limit.2.1,hc]) hs fs g hm.le

section Rounding
variable {ι : Type} [Fintype ι]

/-- If loss outside a prescribed support is already covered by the
    input error, only the support size enters the extra loss. -/
theorem on_support (s : Finset ι) (a b : ι → ℝ) (r : ℝ)
    (inside : ∀ i ∈ s, a i ≤ b i+r) (outside : ∀ i ∉ s, a i ≤ b i) :
    ∑ i, a i ≤ ∑ i, b i+s.card*r := by
  classical
  calc
    _ ≤ ∑ i, (b i+if i ∈ s then r else 0) := by
      apply sum_le_sum
      intro i _
      by_cases h : i ∈ s
      · simpa only [ite_eq_left h] using inside i h
      · simpa only [ite_eq_right h,add_zero] using outside i h
    _ = _ := by rw [sum_add_distrib,← sum_filter]; simp

/-- Cumulative rounding is charged only on the planned support.
    Outside it, both samples lie between zero and the available mass. -/
theorem selected [DecidableEq ι] (s : Finset ι) (u v m : ι → ℝ) (r : ℝ)
    (hi : ∀ i ∈ s, |u i-v i| ≤ r)
    (ho : ∀ i ∉ s, u i ∈ Set.Icc 0 (m i) ∧ v i ∈ Set.Icc 0 (m i)) :
    ∑ i, |u i-v i| ≤ (∑ i ∈ sᶜ, m i)+s.card*r := by
  classical
  have eq : ∑ i, (if i ∈ sᶜ then m i else 0) = ∑ i ∈ sᶜ, m i := by
    rw [← sum_filter]
    congr 1
    ext i
    simp
  rw [← eq]
  apply on_support
  · intro i h
    simpa [h] using hi i h
  · intro i h
    rw [ite_eq_left (mem_compl.mpr h), abs_le]
    obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := ho i h
    constructor <;> linarith

/-- Equation (2) of the support note, including the zero cell. -/
theorem cell {x y n : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hn : 0 < n) :
    |x-(⌊n*y⌋₊:ℝ)/n| ≤ |x-y|+min x (1/n) := by
  have lo : 0 ≤ (⌊n*y⌋₊:ℝ)/n := by positivity
  have up : (⌊n*y⌋₊:ℝ)/n ≤ y := by
    rw [div_le_iff₀ hn,mul_comm y]
    exact Nat.floor_le (mul_nonneg hn.le hy)
  have d : y ≤ (⌊n*y⌋₊:ℝ)/n+1/n := by
    rw [← add_div,le_div_iff₀ hn,mul_comm y]
    exact (Nat.lt_floor_add_one _).le
  have a := abs_nonneg (x-y)
  have b := le_abs_self (x-y)
  have c := neg_le_abs (x-y)
  have z : 0 ≤ 1/n := by positivity
  rw [← min_add_add_left, le_min_iff, abs_le, abs_le]
  constructor <;> constructor <;> linarith

theorem table (s : Finset ι) (x y : ι → ℝ) {n : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hn : 0 < n)
    (hs : ∀ i ∉ s, x i = 0) :
    ∑ i, |x i-(⌊n*y i⌋₊:ℝ)/n| ≤ ∑ i, |x i-y i|+s.card*(1/n) := by
  apply on_support
  · intro i _
    exact (cell (hx i) (hy i) hn).trans (add_le_add le_rfl (min_le_right _ _))
  · intro i h
    apply (cell (hx i) (hy i) hn).trans
    rw [hs i h,min_eq_left (by positivity),add_zero]

end Rounding

section Sampling
variable {ι Ω : Type} [Fintype ι] [Fintype Ω]

/-- The weighted first absolute moment is controlled by the second moment. -/
theorem moment (w Z : Ω → ℝ) (hw : ∀ t, 0 ≤ w t) (h1 : ∑ t, w t = 1) :
    (∑ t, w t*|Z t|)^2 ≤ ∑ t, w t*Z t^2 := by
  let a := ∑ t, w t*|Z t|
  have s : ∑ t, (2*a*(w t*|Z t|) - a^2*w t) ≤ ∑ t, w t*Z t^2 := by
    apply sum_le_sum
    intro t _
    have z := mul_nonneg (hw t) (sq_nonneg (|Z t|-a))
    rw [sub_sq,sq_abs] at z
    linarith only [z]
  rw [sum_sub_distrib,← mul_sum,← mul_sum,h1] at s
  change 2*a*a - a^2*1 ≤ _ at s
  change a^2 ≤ _
  linarith only [s]

/-- Conditional histogram inequality. On the complement of the planned
    support the expected absolute error is exactly the difference in means.
    The variance hypothesis is needed only on the planned support. -/
theorem sampling (s : Finset ι) (w : Ω → ℝ) (Y : ι → Ω → ℝ) (x y : ι → ℝ)
    {N d : ℝ} (hw : ∀ t, 0 ≤ w t) (h1 : ∑ t, w t = 1)
    (hX : ∀ i ∉ s, x i = 0) (hY : ∀ i t, 0 ≤ Y i t)
    (hy : ∀ i, ∑ t, w t*Y i t = y i)
    (hv : ∑ i ∈ s, ∑ t, w t*(Y i t-y i)^2 ≤ 1/N)
    (hd : 0 ≤ d) (cap : (s.card:ℝ)/N ≤ d^2) :
    ∑ i, ∑ t, w t*|Y i t-x i| ≤ ∑ i, |y i-x i| + d := by
  classical
  let f (i : ι) := ∑ t, w t*|Y i t-y i|
  have m : ∑ i ∈ s, f i^2 ≤ 1/N := by
    apply le_trans _ hv
    exact sum_le_sum (fun i _ => moment w (fun t => Y i t-y i) hw h1)
  have a : ∑ i ∈ s, f i ≤ d := by
    apply le_of_sq_le_sq _ hd
    have c := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at c
    apply c.trans
    apply (mul_le_mul_of_nonneg_left m (by positivity : (0:ℝ) ≤ s.card)).trans
    simpa only [mul_one_div] using cap
  calc
    _ ≤ ∑ i, (|y i-x i|+if i ∈ s then f i else 0) := by
      apply sum_le_sum
      intro i _
      by_cases h : i ∈ s
      · rw [ite_eq_left h,add_comm]
        calc
          _ ≤ ∑ t, w t*(|Y i t-y i|+|y i-x i|) :=
            sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (hw t))
          _ = _ := by simp only [mul_add,sum_add_distrib,← sum_mul,h1,one_mul,f]
      · simp only [ite_eq_right h,hX i h,sub_zero,add_zero,abs_of_nonneg (hY i _)]
        rw [hy i]
        exact le_abs_self _
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter]
      simpa using add_le_add (le_refl (∑ i, |y i-x i|)) a

end Sampling

section Variance
variable {Ω ι J : Type} [Fintype Ω] [Fintype J]

/-- Second moment of one conditional frequency. Bernoulli indicators
    may have different success probabilities. Pairwise centering suffices. -/
theorem coordinate (w : Ω → ℝ) (X : J → Ω → ℝ) (p : J → ℝ) (N : ℝ)
    (h1 : ∑ t, w t = 1) (bits : ∀ j t, X j t ^ 2 = X j t)
    (mean : ∀ j, ∑ t, w t*X j t = p j)
    (off : ∀ i j, i ≠ j → ∑ t, w t*((X i t-p i)*(X j t-p j)) ≤ 0) :
    ∑ t, w t*((∑ j, X j t)/N - (∑ j, p j)/N)^2 ≤ (∑ j, p j) / N^2 := by
  classical
  let z (i : J) (t : Ω) := X i t-p i
  have diagonal (i : J) : ∑ t, w t*(z i t*z i t) ≤ p i := by
    have h : ∑ t, w t*(z i t*z i t) =
        ∑ t, (w t*X i t-2*p i*(w t*X i t)+p i^2*w t) := by
      apply sum_congr rfl
      intro t _
      rw [← sq,show z i t = X i t-p i from rfl,sub_sq,bits]
      ring
    rw [h,sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,h1,mean]
    linarith only [sq_nonneg (p i)]
  have line (i : J) : ∑ t, w t*(z i t * ∑ j, z j t) ≤ p i := by
    simp only [mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ j, if i = j then p i else 0 := by
        apply sum_le_sum
        intro j _
        split
        · subst j; exact diagonal i
        · exact off _ _ (by assumption)
      _ = _ := by simp
  have total : ∑ t, w t*(∑ j, z j t)^2 ≤ ∑ j, p j := by
    simp only [sq,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    simpa only [mul_sum,mul_comm] using line i
  simp only [← sub_div,← sum_sub_distrib,div_pow,← mul_div_assoc]
  simpa only [div_eq_mul_inv,sum_mul,z] using
    div_le_div_of_nonneg_right total (sq_nonneg N)

/-- Sum only over the planned support. Each job contributes a unit
    vector or zero, so the total mass of its marginals is at most one. -/
theorem variance (s : Finset ι) (w : Ω → ℝ) (X : ι → J → Ω → ℝ)
    (p : ι → J → ℝ) {N : ℝ} (hn : 0 < N) (h1 : ∑ t, w t = 1)
    (bits : ∀ i j t, X i j t ^ 2 = X i j t)
    (mean : ∀ i j, ∑ t, w t*X i j t = p i j)
    (off : ∀ i j k, j ≠ k → ∑ t, w t*((X i j t-p i j)*(X i k t-p i k)) ≤ 0)
    (mass : ∑ i ∈ s, ∑ j, p i j ≤ N) :
    ∑ i ∈ s, ∑ t, w t*((∑ j, X i j t)/N - (∑ j, p i j)/N)^2 ≤ 1/N := by
  apply (sum_le_sum (s := s) (fun i _ =>
    coordinate w (X i) (p i) N h1 (bits i) (mean i) (off i))).trans
  have bound := div_le_div_of_nonneg_right mass (sq_nonneg N)
  rw [show N / N^2 = 1 / N by field_simp] at bound
  simpa only [div_eq_mul_inv,sum_mul] using bound

end Variance

section Products
variable {ι J : Type} [Fintype ι] [Fintype J]

structure Law (u : ι → ℝ) : Prop where
  pos : ∀ i, 0 ≤ u i
  total : ∑ i, u i = 1

def gap (x y : ι → ℝ) := ∑ i, |x i-y i|
def scaled (p : ℝ) (u : ι → ℝ) (i : ι) := p*u i
def paired (u : ι → ℝ) (v : J → ℝ) (i : ι × J) := u i.1*v i.2

theorem gap_triangle (x y z : ι → ℝ) : gap x z ≤ gap x y+gap y z := by
  unfold gap
  rw [← sum_add_distrib]
  exact sum_le_sum (fun i _ => abs_sub_le _ _ _)

theorem scale_gap (x y : ι → ℝ) {p : ℝ} (hp : 0 ≤ p) :
    gap (scaled p x) (scaled p y) = p*gap x y := by
  simp only [gap,scaled,← mul_sub,abs_mul,abs_of_nonneg hp,mul_sum]

theorem Law.change {u : ι → ℝ} (hu : Law u) (a b : ℝ) :
    gap (scaled a u) (scaled b u) = |a-b| := by
  simp only [gap,scaled,← sub_mul,abs_mul,abs_of_nonneg (hu.pos _),← mul_sum,hu.total,mul_one]

theorem Law.mass_gap {u v : ι → ℝ} (hu : Law u) (hv : Law v) (a b : ℝ) :
    |a-b| ≤ gap (scaled a u) (scaled b v) := by
  have h := abs_sum_le_sum_abs (fun i => scaled a u i-scaled b v i) univ
  rw [sum_sub_distrib] at h
  simp only [scaled,← mul_sum,hu.total,hv.total,mul_one] at h
  exact h

/-- Works when one or both observed masses are zero. -/
theorem Law.portion {u v : ι → ℝ} (hu : Law u) (hv : Law v) (a b p : ℝ)
    (hp : 0 ≤ p) (ha : p ≤ a) :
    p*gap u v ≤ 2*gap (scaled a u) (scaled b v) := by
  have h := gap_triangle (scaled a u) (scaled b v) (scaled a v)
  rw [scale_gap _ _ (hp.trans ha),hv.change,abs_sub_comm b] at h
  have g : 0 ≤ gap u v := sum_nonneg (fun _ _ => abs_nonneg _)
  linarith only [h,hu.mass_gap hv a b,mul_le_mul_of_nonneg_right ha g]

theorem Law.product {u : ι → ℝ} {v : J → ℝ} (hu : Law u) (hv : Law v) :
    Law (paired u v) := by
  constructor
  · exact fun i => mul_nonneg (hu.pos _) (hv.pos _)
  · simp only [Fintype.sum_prod_type,paired,← mul_sum,hv.total,mul_one,hu.total]

theorem product_gap {u u' : ι → ℝ} {v v' : J → ℝ} (hu : Law u') (hv : Law v) :
    gap (paired u v) (paired u' v') ≤ gap u u'+gap v v' := by
  apply (gap_triangle _ (paired u' v) _).trans
  apply add_le_add
  · simp only [gap,Fintype.sum_prod_type,paired,← sub_mul,abs_mul,abs_of_nonneg (hv.pos _),
      ← mul_sum,hv.total,mul_one,le_refl]
  · simp only [gap,Fintype.sum_prod_type,paired,← mul_sub,abs_mul,abs_of_nonneg (hu.pos _),
      ← mul_sum,← sum_mul,hu.total,one_mul,le_refl]

theorem split_gap {u v : ι → ℝ} {p : ℝ} (hv : Law v) (hp : 0 ≤ p) (q : ℝ) :
    gap (scaled p u) (scaled q v) ≤ p*gap u v+|p-q| := by
  have g := gap_triangle (scaled p u) (scaled p v) (scaled q v)
  rwa [scale_gap _ _ hp,hv.change] at g

/-- Uniform variation of the designated product and of both samples.
    All four laws may be chosen arbitrarily at mass zero. -/
theorem designated {u u' : ι → ℝ} {v v' : J → ℝ}
    (a : Law u) (b : Law u') (c : Law v) (d : Law v')
    {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (m' n' : ℝ) :
    let p := min m n
    let q := min m' n'
    let e := gap (scaled m u) (scaled m' u')+gap (scaled n v) (scaled n' v')
    gap (scaled p (paired u v)) (scaled q (paired u' v')) ≤ 3*e ∧
    gap (scaled p u) (scaled q u') + gap (scaled p v) (scaled q v') ≤ 4*e := by
  intro p q e
  have hp := le_min hm hn
  have bound : |p-q| ≤ e := by
    have f := abs_le.mp (a.mass_gap b m m')
    have g := abs_le.mp (c.mass_gap d n n')
    unfold p q e
    rw [abs_le]
    rcases le_total m n with h|h <;> rcases le_total m' n' with t|t
    · rw [min_eq_left h,min_eq_left t]
      constructor <;> linarith
    · rw [min_eq_left h,min_eq_right t]
      constructor <;> linarith
    · rw [min_eq_right h,min_eq_left t]
      constructor <;> linarith
    · rw [min_eq_right h,min_eq_right t]
      constructor <;> linarith
  have f := a.portion b m m' p hp (min_le_left _ _)
  have g := c.portion d n n' p hp (min_le_right _ _)
  constructor
  · have h := split_gap (u := paired u v) (b.product d) hp q
    have i := mul_le_mul_of_nonneg_left (product_gap (u := u) (v' := v') b c) hp
    dsimp only [e,p] at *
    linarith only [h,i,bound,f,g]
  · have h := split_gap (u := u) b hp q
    have i := split_gap (u := v) d hp q
    dsimp only [e,p] at *
    linarith only [h,i,bound,f,g]

/-- The half-weighted product before forgetting the two orders. -/
theorem ordinary {u v : ι → ℝ} (a : Law u) (b : Law v) {m : ℝ} (hm : 0 ≤ m) (n : ℝ) :
    gap (scaled (m/2) (paired u u)) (scaled (n/2) (paired v v)) ≤
      (5/2)*gap (scaled m u) (scaled n v) := by
  have f := a.portion b m n m hm le_rfl
  have h := split_gap (u := paired u u) (b.product b) (show 0 ≤ m/2 by positivity) (n/2)
  have i := mul_le_mul_of_nonneg_left (product_gap (u := u) (v' := v) b a) hm
  rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  linarith only [f,h,i,a.mass_gap b m n]

/-- Forgetting order or merging observationally identical cells cannot
    increase the first absolute error. -/
theorem collapse [DecidableEq J] (f : ι → J) (x y : ι → ℝ) :
    gap (fun j => ∑ i, if f i = j then x i else 0)
        (fun j => ∑ i, if f i = j then y i else 0) ≤ gap x y := by
  unfold gap
  simp only [← sum_sub_distrib]
  calc
    _ ≤ ∑ j, ∑ i, if f i = j then |x i-y i| else 0 := by
      apply sum_le_sum
      intro j _
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro i _
      split <;> simp
    _ = _ := by rw [sum_comm]; simp

end Products

end
end HeapBounds.SparseBudget

/-! Specialize the starts and prices from PairingReach, PairingFamily,
    PairingTriple and PairingSpent to a given k ≥ 9. These are the
    unmodified policies and ledger of the published library. -/
namespace HeapBounds.Inventory.Pairing.ConcreteRun
open Lower Lower.Sorting Truncation Truncation.Concrete Transition
open Boundary hiding u
open Pricing Exposure Upper.Wake Upper HeldVisit.Physical HeldSites.Calendar
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option Elab.async false
set_option linter.concreteInstances false
attribute [local instance] Routed.states s6 s7 Routed.c5 Routed.c6 Routed.c7
attribute [local instance] small live5 live6 live7 ord5 ord6 ord7 out5 out6 upper5 upper6
variable [LinearOrder Lower.Sorting.State] [LinearOrder layer5.S]
    [LinearOrder layer6.S] [LinearOrder layer7.S] {k : ℕ}

omit [LinearOrder layer6.S] [LinearOrder layer7.S] in
theorem startsFive (hk : 9 ≤ k) : x5.Starts (d := b5 k) (start k) (rows5 k) := by
  have h : 6 ≤ k := by omega
  have m : (2:ℕ)^k/64 = 2^(b5 k+1) := by
    have e : k = (b5 k+1)+6 := by unfold b5 depth; omega
    conv_lhs => lhs; rw [e,pow_add]
    exact Nat.mul_div_cancel _ (by decide)
  refine ⟨⟨?_,?_,?_⟩,?_,?_,positive63 h⟩
  · rw [start,List.length_range,m]
  · intro σ
    rw [rows5,List.length_map,length63,m]
  · refine ⟨_,_,_,history63 h,?_,?_⟩
    · intro σ τ e
      exact congrArg (List.map (row5 _)) (Prod.mk.inj e).2
    · intro σ
      unfold frame rows5
      simp only [List.map_map,Function.comp_def,row5_order]
      exact Forest.Same.refl _
  · intro σ
    exact ready5_rows σ (.inl default63) _ _ (marks_eq σ)
  · rw [pow_succ] at m
    omega

omit [LinearOrder layer7.S] in
theorem startsSix (hk : 9 ≤ k) : x6.Starts (d := b6 k) (rest k) (rows6 k) := by
  have g := startsFive hk
  refine ⟨g.continue,?_,?_,g.positive⟩
  · intro σ
    have q := x5.before_pass (k := k) g.exactList.roots (g.exactList.size σ)
    exact x5.higher_ready b5 start rows5 (.inl default127) (k := k) (σ := σ)
      (q.2.2.1.le.trans g.fits)
  · have t := g.fits
    change 2^(b6 k+1) ≤ _ at t
    rw [pow_succ] at t
    omega

theorem startsSeven (hk : 9 ≤ k) :
    x7.Starts (d := depth k) (Rule.dropRoots b6 rest k) (rows7 k) := by
  have g := startsSix hk
  refine ⟨g.continue,?_,?_,g.positive⟩
  · intro σ
    have q := x6.before_pass (k := k) g.exactList.roots (g.exactList.size σ)
    exact x6.higher_ready b6 rest rows6 (.inl default255) (k := k) (σ := σ)
      (q.2.2.1.le.trans g.fits)
  · have t := g.fits
    change 2^(depth k+1) ≤ _ at t
    rw [pow_succ] at t
    omega

theorem surchargeAt (hk : 9 ≤ k) :
    Upper.Wake.premium x5 x6 x7 (depth k) k =
      x5.amount (b5 k) k + (x6.amount (b6 k) k + x7.amount (depth k) k) := by
  have p : Inventory.avg (fun σ =>
      Upper.Wake.triple x5 x6 x7 (depth k) k (start k) ((rows5 k σ).map Row.token)) / (2:ℝ)^k =
      x5.amount (b5 k) k + (x6.amount (b6 k) k + x7.amount (depth k) k) := by
    unfold Upper.Wake.triple
    erw [(startsFive hk).value a63 c5]
    refine congrArg (x5.amount (b5 k) k + ·) ?_
    refine ((startsSix hk).value a127 c6 (fun zs => x7.price (depth k) k
      (Rule.dropRoots b6 rest k) zs (fun _ => 0))).trans ?_
    refine congrArg (x6.amount (b6 k) k + ·) ?_
    refine ((startsSeven hk).value a255 c7 (fun _ => 0)).trans ?_
    rw [avg_const,zero_div,add_zero]
    rfl
  refine Eq.trans ?_ p
  apply congrArg (· / (2:ℝ)^k)
  apply congrArg Inventory.avg
  funext σ
  rw [Upper.Wake.bill,← marks_eq σ]
  unfold rows5
  erw [List.map_map,List.map_map]
  refine congrArg (Upper.Wake.triple x5 x6 x7 (depth k) k (start k)) ?_
  exact List.map_congr_left fun x _ => (row5_token (b5 k+1) x).symm

theorem validAt (hk : 9 ≤ k) : (book k).valid k := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  obtain ⟨z,a,hz,g,y,b⟩ := full_program x5 x6 x7 (depth k) k (by unfold depth; omega)
  refine ⟨z,a,hz,g,y,?_⟩
  rw [b,surchargeAt hk,expense5 hk,expense6 hk,expense7 hk,sum_book]

end
end HeapBounds.Inventory.Pairing.ConcreteRun

namespace HeapBounds.SparseBudget
open HeapBounds.Tree Finset Truncation Truncation.Concrete Truncation.Concrete.Boundary
open Inventory Inventory.Lower.Sorting Inventory.Pairing ConcreteRun Filter
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
set_option Elab.async false
set_option linter.concreteInstances false

/-- A nonnegative variance bound for the extra first absolute error.
    This formulation needs no evaluation of square roots. -/
def Stage (e d v : ℝ) : Prop := ∃ a : ℝ, e ≤ d+a ∧ a^2 ≤ v

def left : ℝ := 98354130756525
def right : ℝ := 74685008328941467800254208
def rest : ℝ := 160628484563669762416644672
def cells : ℝ := 4*2^88 + left*right + rest*(rest+1)/(2*510)

/-- Hypotheses (1), (3) and (4) in support.md. The real parameter r
    is the reciprocal of the number of height-eight positions. -/
structure Bounds (r : ℝ) (e d : ℕ → ℝ) : Prop where
  s2 : Stage (e 2) 0 (5*r)
  d3 : d 3 ≤ 5*e 2+10*r
  s3 : Stage (e 3) (d 3) (51*r)
  d4 : d 4 ≤ 705*e 3+98*r
  s4 : Stage (e 4) (d 4) (586*r)
  d5 : d 5 ≤ 76*e 4+14*586^2*r
  s5 : Stage (e 5) (d 5) (2^36*r)
  d6 : d 6 ≤ 38*e 5+7*2^72*r
  s6 : Stage (e 6) (d 6) (2^43*r)
  d7 : d 7 ≤ 38*e 6+7*2^86*r
  s7 : Stage (e 7) (d 7) (2^88*r)
  d8 : d 8 ≤ 38*e 7+cells*r

def charge (e d : ℕ → ℝ) : ℝ :=
  8*(d 3+d 4+d 5+e 5+d 6+d 7)+18/512*d 8

theorem Stage.step {e d D t : ℝ} (s : Stage e d (D*(t/2^206)))
    (B C : ℝ) (ht : 1 ≤ t) (hd : d ≤ B*t)
    (h0 : B ≤ C) (h1 : D/2^206 ≤ (C-B)^2) :
    e ≤ C*t ∧ d ≤ C*t := by
  obtain ⟨a,g,h⟩ := s
  have hn : 0 ≤ t := by linarith only [ht]
  have h2 : a ≤ (C-B)*t := by
    apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr h0) hn)
    calc
      a^2 ≤ D*(t/2^206) := h
      _ = D/2^206*t := by ring
      _ ≤ (C-B)^2*t := mul_le_mul_of_nonneg_right h1 hn
      _ ≤ (C-B)^2*t^2 := mul_le_mul_of_nonneg_left (by nlinarith only [ht]) (sq_nonneg _)
      _ = _ := (mul_pow _ _ _).symm
  exact ⟨by linarith only [g,hd,h2], hd.trans (mul_le_mul_of_nonneg_right h0 hn)⟩

theorem budget {t : ℝ} {e d : ℕ → ℝ} (ht : 1 ≤ t) (b : Bounds (t/2^206) e d) :
    charge e d < t/10^14 := by
  have e2 := (b.s2.step 0 (1/2^101) ht (by simp) (by norm_num) (by norm_num)).1
  have a3 := b.s3.step (5/2^101+10/2^206) (1/2^98) ht
    (by linarith only [b.d3,e2]) (by norm_num) (by norm_num)
  have a4 := b.s4.step (705/2^98+98/2^206) (1/2^88) ht
    (by linarith only [b.d4,a3.1]) (by norm_num) (by norm_num)
  have a5 := b.s5.step (76/2^88+14*586^2/2^206) (1/2^81) ht
    (by linarith only [b.d5,a4.1]) (by norm_num) (by norm_num)
  have a6 := b.s6.step (38/2^81+7*2^72/2^206) (1/2^75) ht
    (by linarith only [b.d6,a5.1]) (by norm_num) (by norm_num)
  have a7 := b.s7.step (38/2^75+7*2^86/2^206) (1/2^58) ht
    (by linarith only [b.d7,a6.1]) (by norm_num) (by norm_num)
  have a8 : d 8 ≤ 9/(8*2^42)*t := by
    have h := b.d8
    unfold cells left right rest at h
    linarith only [ht,h,a7.1]
  unfold charge
  linarith only [a3.2,a4.2,a5.1,a5.2,a6.2,a7.2,a8,ht]

/-- Remaining hypotheses on a normalized mean. For a particular ledger the
    paper supplies the estimates on its inventories and pair tables and
    bounds the effect on the mean by the finite charge below. -/
def Accounted (k : ℕ) (r : ℝ) : Prop :=
  ∃ e d : ℕ → ℝ, Bounds (1/2^(k-9)) e d ∧
    |r-kernels.series.sum (k-1)| ≤ charge e d

theorem pass {k : ℕ} {t r u c : ℝ} (hk : 9 ≤ k) (ht : 1 ≤ t)
    (hscale : (1:ℝ)/2^(k-9)=t/2^206) (a : Accounted k r)
    (hu : coefficient ≤ u) (slack : (u+t/10^14)*2^k+2*((k:ℝ)+2) < c*2^k) :
    r*2^k+2*((k:ℝ)+2) < c*2^k := by
  obtain ⟨e,d,b,h⟩ := a
  rw [hscale] at b
  have estimate := (abs_le.mp h).2.trans_lt (budget ht b)
  have aux : (4:ℝ) ≤ ((k-1:ℕ):ℝ) := by exact_mod_cast (show 4 ≤ k-1 by omega)
  have tail : kernels.series.sum (k-1) ≤ coefficient :=
    sub_nonneg.mp ((div_nonneg (sub_nonneg.mpr aux) (by positivity)).trans
      (ShortGrid.signed_tail (k-1) (by omega)).1)
  have raw : r < u+t/10^14 := by
    exact (sub_lt_iff_lt_add.mp estimate).trans_le (by rw [add_comm]; exact add_le_add (tail.trans hu) le_rfl)
  exact (add_lt_add_left (mul_lt_mul_of_pos_right raw (by positivity : (0:ℝ) < 2^k)) _).trans slack

theorem pass189 {r : ℝ} (a : Accounted 189 r) :
    r*2^189+2*((189:ℕ)+2:ℝ) < 1.518977*2^189 :=
  pass (by decide) (by norm_num : (1:ℝ) ≤ 2^26) (by norm_num) a
    coefficient_limit.2.2 (by norm_num)

theorem pass215 {r : ℝ} (a : Accounted 215 r) :
    r*2^215+2*((215:ℕ)+2:ℝ) < 1.518976305915*2^215 :=
  pass (by decide) le_rfl (by norm_num) a
    (show coefficient ≤ 1.5189763059149868007 by linarith only [ShortGrid.enclosure.2]) (by norm_num)

variable [LinearOrder Lower.Sorting.State] [LinearOrder layer5.S]
    [LinearOrder layer6.S] [LinearOrder layer7.S]

theorem from_book {k : ℕ} {c : ℝ} (hk : 9 ≤ k) (hc : 3/2 ≤ c)
    (test : ∀ {r}, Accounted k r → r*2^k+2*((k:ℝ)+2) < c*2^k)
    (a : Accounted k (book k).f8) : AllSizes k c := by
  obtain ⟨s,p,hs,fs,g,m⟩ := (validAt hk).2.2.2.2
  have h := test a
  exact reuse hc hs fs g (by rw [m]; linarith only [h])

theorem at189 : Accounted 189 (book 189).f8 → AllSizes 189 1.518977 :=
  from_book (k := 189) (c := 1.518977) (by decide) (by norm_num) (@pass189)

theorem at215 : Accounted 215 (book 215).f8 → AllSizes 215 1.518976305915 :=
  from_book (k := 215) (c := 1.518976305915) (by decide) (by norm_num) (@pass215)

end
end HeapBounds.SparseBudget
