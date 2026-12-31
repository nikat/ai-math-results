import HeapBounds.Schedule
import HeapBounds.Seven
import HeapBounds.Relabel

/-!
Initialization on disjoint seven-key blocks in heap array order. Counts
are in units per group of 31 (that is, 32 times a count divided by 2^k).
The relative order of every block is computed from the same ambient rank
assignment. Pairwise decorrelation is proved by permuting one block.
-/
namespace HeapBounds.Inventory.Lower
open Filter Topology Finset
noncomputable section

def compress {m n : ℕ} (e : Fin m ↪ Fin n) (σ : Ranks n) : Ranks m :=
  Classical.choose (relative_ranks e σ)

theorem compress_le {m n : ℕ} (e : Fin m ↪ Fin n) (σ : Ranks n) (i j : Fin m) :
    compress e σ i ≤ compress e σ j ↔ σ (e i) ≤ σ (e j) :=
  Classical.choose_spec (relative_ranks e σ) i j

private theorem unique_aux {m : ℕ} {a b : Ranks m}
    (h : ∀ i j, a i ≤ a j ↔ b i ≤ b j) (i : Fin m) : a i ≤ b i := by
  have mono : StrictMono (fun j => b (a.symm j)) := by
    intro u v uv
    exact lt_of_not_ge (fun h' => uv.not_ge (by
      simpa using (h _ _).mpr h'))
  simpa using (mono.le_apply (x := a i))

theorem compress_unique {m n : ℕ} (e : Fin m ↪ Fin n) (σ : Ranks n) (a : Ranks m)
    (h : ∀ i j, a i ≤ a j ↔ σ (e i) ≤ σ (e j)) : compress e σ = a := by
  apply Equiv.ext
  intro i
  have he : ∀ i j, compress e σ i ≤ compress e σ j ↔ a i ≤ a j :=
    fun i j => (compress_le e σ i j).trans (h i j).symm
  exact le_antisymm (unique_aux he i) (unique_aux (fun x y => (he x y).symm) i)

/-- A zero-sum statistic of one block has zero cross moment with any
statistic of a disjoint block, on the full sample of rank permutations. -/
theorem disjoint_cross {m n r : ℕ} (e : Fin m ↪ Fin n) (d : Fin r ↪ Fin n)
    (disj : ∀ i j, e i ≠ d j) (f : Ranks m → ℝ) (g : Ranks r → ℝ)
    (zero : ∑ τ, f τ = 0) :
    ∑ σ : Ranks n, f (compress e σ) * g (compress d σ) = 0 := by
  classical
  let a := Equiv.ofInjective e e.injective
  let extend : Ranks m → Ranks n := fun π => π.extendDomain a
  have fixed (π : Ranks m) (i : Fin r) : extend π (d i) = d i :=
    Equiv.Perm.extendDomain_apply_not_subtype π a (fun ⟨j,h⟩ => disj j i h)
  have act (π : Ranks m) (i : Fin m) : extend π (e i) = e (π i) :=
    Equiv.Perm.extendDomain_apply_image π a i
  let F := fun σ => f (compress e σ) * g (compress d σ)
  have row (σ : Ranks n) : (∑ π : Ranks m, F (σ * extend π)) = 0 := by
    have eq (π : Ranks m) :
        F (σ * extend π) = f (Equiv.mulLeft (compress e σ) π) * g (compress d σ) := by
      have hl : compress e (σ * extend π) = compress e σ * π := by
        apply compress_unique
        intro i j
        simp only [Equiv.Perm.mul_apply,act,compress_le]
      have hr : compress d (σ * extend π) = compress d σ := by
        apply compress_unique
        intro i j
        simp only [Equiv.Perm.mul_apply,fixed,compress_le]
      unfold F
      rw [hl,hr]
      rfl
    simp only [eq,← sum_mul,Equiv.sum_comp,zero,zero_mul]
  have double := sum_congr (s₁ := univ) rfl (fun σ _ => row σ)
  have col (π : Ranks m) : (∑ σ : Ranks n, F (σ * extend π)) = ∑ σ, F σ :=
    Equiv.sum_comp (Equiv.mulRight (extend π)) F
  rw [sum_comm] at double
  simp only [col,sum_const,card_univ,nsmul_eq_mul,mul_zero] at double
  have hp : (0 : ℝ) < Fintype.card (Ranks m) := by exact_mod_cast Fintype.card_pos
  exact (mul_eq_zero.mp double).resolve_left hp.ne'


/-- The input array of local ranks, in the order root, children, leaves. -/
def array (τ : Ranks 7) := List.ofFn (fun i : Fin 7 => (τ i).val)

theorem array_inj : Function.Injective array := by
  intro a b eq
  exact Equiv.ext (fun i => Fin.ext (congrFun (List.ofFn_injective eq) i))

theorem array_mem (τ : Ranks 7) : array τ ∈ Seven.inputs := by
  have nd : (array τ).Nodup :=
    List.nodup_ofFn.mpr (fun _ _ eq => τ.injective (Fin.ext eq))
  apply (Seven.inputs_exact _).mpr
  apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
  intro i
  rw [array,List.mem_ofFn,List.mem_range]
  constructor
  · rintro ⟨_,rfl⟩
    exact Fin.isLt _
  · intro hi
    exact ⟨τ.symm ⟨i,hi⟩, by simp⟩

theorem rank_card : Fintype.card (Ranks 7) = 5040 := by
  unfold Ranks
  rw [Fintype.card_perm,Fintype.card_fin]
  decide

theorem array_enum : univ.image array = Seven.inputs.toFinset := by
  apply eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨τ,_,rfl⟩ := mem_image.mp hw
    exact List.mem_toFinset.mpr (array_mem τ)
  · rw [List.toFinset_card_of_nodup Seven.inputs_once,Seven.exactLaw.1,
      card_image_of_injective _ array_inj,card_univ,rank_card]

def flag (j : ℕ) (τ : Ranks 7) : ℝ :=
  if (Seven.kind (Seven.build (array τ)) == j) = true then 1 else 0

theorem sum_flag (j : ℕ) : ∑ τ, flag j τ = (Seven.frequency j : ℝ) := by
  let I := fun w => (Seven.kind (Seven.build w) == j)
  have freq : Seven.frequency j = (Seven.inputs.filter I).length :=
    List.countP_eq_length_filter
  rw [freq,← List.toFinset_card_of_nodup (Seven.inputs_once.filter I),
    List.toFinset_filter,← array_enum,filter_image,card_image_of_injective _ array_inj]
  exact sum_boole (fun τ => I (array τ) = true) univ

def prob (j : ℕ) : ℝ := (Seven.frequency j : ℝ) / 5040

theorem prob_values : prob 0 = 2/21 ∧ prob 1 = 1/21 ∧ prob 2 = 8/21 ∧
    prob 3 = 8/21 ∧ prob 4 = 2/21 := by
  have h := Seven.exactLaw.2.1
  simp only [List.cons.injEq] at h
  norm_num [prob,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1]

theorem prob_bounds (j : ℕ) : 0 ≤ prob j ∧ prob j ≤ 1 := by
  have h : Seven.frequency j ≤ 5040 := by
    rw [Seven.frequency,List.countP_eq_length_filter,← Seven.exactLaw.1]
    exact List.length_filter_le _ _
  unfold prob
  exact ⟨by positivity,(div_le_one (by norm_num)).mpr (by exact_mod_cast h)⟩

def fluctuation (j : ℕ) (τ : Ranks 7) : ℝ := 32 * (flag j τ - prob j)

theorem fluctuation_sum (j : ℕ) : ∑ τ, fluctuation j τ = 0 := by
  unfold fluctuation
  rw [← mul_sum,sum_sub_distrib,sum_flag,sum_const,card_univ,rank_card,nsmul_eq_mul,prob]
  push_cast
  ring


/-- The comparison count for each selected block in the ambient order. -/
def localCost (τ : Ranks 7) := (Seven.build (array τ)).comparisons

theorem localCost_sum : ∑ τ, localCost τ = 35760 := by
  let f : List ℕ → ℕ := fun w => (Seven.build w).comparisons
  change (∑ τ, f (array τ)) = _
  rw [← sum_image (f := f) array_inj.injOn,array_enum,List.sum_toFinset _ Seven.inputs_once]
  exact Seven.exactLaw.2.2

theorem localCost_average {k : ℕ} (e : Fin 7 ↪ Fin (2^k-1)) :
    avg (fun σ : Sample k => (localCost (compress e σ) : ℝ)) = 149 / 21 := by
  let C := fun τ : Ranks 7 => (localCost τ : ℝ)
  have hr (σ : Sample k) (τ : Ranks 7)
      (h : ∀ i j, (τ i).val ≤ (τ j).val ↔ (σ (e i)).val ≤ (σ (e j)).val) :
      C (compress e σ) = C τ := congrArg C (compress_unique e σ τ h)
  unfold avg
  refine (uniform_restriction e C (fun σ => C (compress e σ)) hr).trans ?_
  dsimp only [C]
  rw [← Nat.cast_sum,localCost_sum,rank_card]
  norm_num

/-- Array positions of block i in a perfect tree on 2^k - 1 labels.
There are M = 2^k / 8 blocks. Indices are zero-based. -/
def position (M i j : ℕ) : ℕ :=
  if j = 0 then M + i - 1
  else if j ≤ 2 then 2*M + 2*i + j - 2
  else 4*M + 4*i + j - 4

theorem position_inj {M i i' : ℕ} (hi : i < M) (hi' : i' < M)
    {j j' : Fin 7} (eq : position M i j = position M i' j') :
    i = i' ∧ j = j' := by
  unfold position at eq
  split_ifs at eq <;> omega

def block (k : ℕ) (i : Fin (2^k)) (hi : i.val < 2^k / 8) : Fin 7 ↪ Fin (2^k-1) where
  toFun j := ⟨position (2^k / 8) i j, by unfold position; split_ifs <;> omega⟩
  inj' := by
    intro j j' eq
    exact (position_inj hi hi (j := j) (j' := j') (congrArg Fin.val eq)).2

theorem block_disjoint {k : ℕ} {i j : Fin (2^k)} (hi : i.val < 2^k / 8)
    (hj : j.val < 2^k / 8) (hne : i ≠ j) :
    ∀ a b, block k i hi a ≠ block k j hj b := by
  intro a b he
  exact hne (Fin.ext (position_inj hi hj (j := a) (j' := b) (congrArg Fin.val he)).1)

theorem centeredBlock {k : ℕ} (e : Fin 7 ↪ Fin (2^k-1)) (f : Ranks 7 → ℝ)
    (hz : ∑ τ, f τ = 0) : avg (fun σ : Sample k => f (compress e σ)) = 0 := by
  unfold avg
  refine (uniform_restriction e f (fun σ => f (compress e σ))
    (fun σ τ h => congrArg f (compress_unique e σ τ h))).trans ?_
  rw [hz, zero_div]

def noise7 (j : ℕ) : Noise where
  term k i σ := if hi : i.val < 2^k / 8 then
    fluctuation j (compress (block k i hi) σ) else 0
  bound := 32
  bounded := by
    intro k i σ
    obtain ⟨l,h⟩ := prob_bounds j
    split
    · rw [abs_le,fluctuation]
      unfold flag
      split <;> constructor <;> linarith
    · simp
  centered k i := by
    by_cases hi : i.val < 2^k / 8
    · simp only [dite_eq_left hi]
      exact centeredBlock _ _ (fluctuation_sum j)
    · simp [hi,avg_const]
  off := by
    intro k i i' ne
    by_cases hi : i.val < 2^k / 8
    · by_cases hi' : i'.val < 2^k / 8
      · simp only [dite_eq_left hi,dite_eq_left hi',avg]
        rw [disjoint_cross _ _ (block_disjoint hi hi' ne) _ _ (fluctuation_sum j)]
        simp
      · simp [hi',avg]
    · simp [hi,avg]

/-- The number of seven-key blocks of type j per 31-key group. -/
def sevens (j : ℕ) : Count := fun k σ =>
  (∑ i : Fin (2^k), if hi : i.val < 2^k / 8 then
    32 * flag j (compress (block k i hi) σ) else 0) / (2 : ℝ)^k

theorem active_sum (k : ℕ) (hk : 3 ≤ k) (a : ℝ) :
    (∑ i : Fin (2^k), if i.val < 2^k / 8 then 32 * a else 0) = (2 : ℝ)^k * (4*a) := by
  have hv : 2^k / 8 < 2^k := by
    have hpos := Nat.two_pow_pos k
    omega
  have eq : (univ.filter fun i : Fin (2^k) => i.val < 2^k / 8) =
      Iio (⟨_,hv⟩ : Fin (2^k)) := by
    ext i
    simp [Fin.lt_def]
  have mul : (2^k / 8 : ℕ) * 8 = 2^k :=
    Nat.div_mul_cancel (pow_dvd_pow 2 hk)
  have cast : (↑(2^k / 8 : ℕ) : ℝ) * 8 = 2^k := by exact_mod_cast mul
  rw [← sum_filter,eq,sum_const,nsmul_eq_mul,Fin.card_Iio]
  dsimp only
  rw [← cast]
  ring

def update7 (j : ℕ) : Update (sevens j) (fun _ _ => 4 * prob j) where
  noise := noise7 j
  round := 0
  budget := by
    filter_upwards [eventually_ge_atTop 3] with k hk
    intro σ
    have eq (i : Fin (2^k)) :
        (if hi : i.val < 2^k / 8 then
          32 * flag j (compress (block k i hi) σ) else 0) =
        (if i.val < 2^k / 8 then 32 * prob j else 0) + (noise7 j).term k i σ := by
      unfold noise7
      by_cases hi : i.val < 2^k / 8 <;> simp [hi,fluctuation] ; ring
    have hsum : sevens j k σ = 4 * prob j + (noise7 j).value k σ := by
      simp only [sevens,eq,sum_add_distrib,active_sum k hk,add_div,Noise.value]
      rw [mul_div_cancel_left₀ _ (by positivity)]
    simp [hsum]

theorem seven_forecast (j : ℕ) : Forecast (sevens j) (4 * prob j) :=
  .step (.const _) (update7 j)


abbrev Raw := ∀ k, Sample k → ℕ

def units (k r : ℕ) : ℝ := 32 * r / (2:ℝ)^k
def norm (X : Raw) : Count := fun k s => units k (X k s)

def raw7 (j : ℕ) : Raw := fun k σ =>
  ∑ i : Fin (2^k), if hi : i.val < 2^k / 8 then
    if (Seven.kind (Seven.build (array (compress (block k i hi) σ))) == j) = true
    then 1 else 0 else 0

theorem raw7_eq (j : ℕ) : norm (raw7 j) = sevens j := by
  funext k σ
  unfold norm raw7 units sevens
  rw [Nat.cast_sum,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases hi : i.val < 2^k / 8 <;> simp [hi,flag,mul_ite]

theorem raw7_forecast (j : ℕ) : Forecast (norm (raw7 j)) (4 * prob j) := by
  rw [raw7_eq]
  exact seven_forecast j

def zeroNoise : Noise where
  term _ _ _ := 0
  bound := 0
  bounded := by simp
  centered := by simp [avg]
  off := by simp [avg]

theorem deterministic_round {X Y : Count} {x : ℝ} (h : Forecast X x) {C : ℝ}
    (e : ∀ k s, |Y k s - X k s| ≤ C / (2 : ℝ)^k) : Forecast Y x := by
  refine .step h ⟨zeroNoise,C,Eventually.of_forall ?_⟩
  intro k σ
  simpa [Noise.value,zeroNoise] using e k σ

theorem min_raw {X Y : Raw} {x y : ℝ} (hx : Forecast (norm X) x)
    (hy : Forecast (norm Y) y) (ne : x ≠ y) :
    Forecast (norm (fun k σ => min (X k σ) (Y k σ))) (min x y) := by
  have eq : norm (fun k σ => min (X k σ) (Y k σ)) =
      (fun k σ => min (norm X k σ) (norm Y k σ)) := by
    funext k σ
    dsimp only [norm,units]
    rcases le_total (X k σ) (Y k σ) with l|l
    · rw [min_eq_left l,min_eq_left]
      exact div_le_div_of_nonneg_right (by gcongr) (by positivity)
    · rw [min_eq_right l,min_eq_right]
      exact div_le_div_of_nonneg_right (by gcongr) (by positivity)
  rw [eq]
  exact hx.minimum hy ne

theorem sub_raw {X Y : Raw} {x y : ℝ} (hx : Forecast (norm X) x)
    (hy : Forecast (norm Y) y) (le : ∀ k σ, Y k σ ≤ X k σ) :
    Forecast (norm (fun k σ => X k σ - Y k σ)) (x-y) := by
  have eq : norm (fun k σ => X k σ - Y k σ) =
      (fun k σ => norm X k σ - norm Y k σ) := by
    funext k σ
    simp only [norm,units,Nat.cast_sub (le k σ),mul_sub,sub_div]
  rw [eq]
  exact hx.sub hy

/-- Quota used for the first (0,3) run, before intersecting with available types. -/
def cap03 : Raw := fun k _ => 999 * 4 * (2^k / 16) / 21000
def target03 : ℝ := 8 * 999 / 21000

theorem forecast_cap03 : Forecast (norm cap03) target03 := by
  apply deterministic_round (C := 64) (.const target03)
  intro k σ
  let a := cap03 k σ
  have lo : 8 * 999 * 2^k ≤ 21000 * (32*a + 64) := by unfold a cap03; omega
  have hi : 21000 * (32*a) ≤ 8 * 999 * 2^k := by unfold a cap03; omega
  have lo' : (8:ℝ) * 999 * 2^k ≤ 21000 * (32*(a:ℝ) + 64) := by exact_mod_cast lo
  have hi' : (21000:ℝ) * (32*(a:ℝ)) ≤ 8 * 999 * 2^k := by exact_mod_cast hi
  change |32*(a:ℝ)/(2:ℝ)^k - 8 * 999 / 21000| ≤ _
  rw [abs_le]
  constructor <;> field_simp <;> linarith

def take03 : Raw := fun k σ => min (raw7 0 k σ) (min (raw7 3 k σ) (cap03 k σ))

theorem forecast_take03 : Forecast (norm take03) target03 := by
  have h := min_raw (raw7_forecast 0) (min_raw (raw7_forecast 3) forecast_cap03
    (by norm_num [target03,prob_values.2.2.2.1]))
    (by norm_num [target03,prob_values.1,prob_values.2.2.2.1])
  rw [prob_values.1,prob_values.2.2.2.1,min_eq_right (by unfold target03; norm_num),
    min_eq_right (by unfold target03; norm_num)] at h
  exact h


/-- Residual same-type runs, after taking the prescribed (0,3) pairs. -/
def remainder (j : ℕ) : Raw := fun k σ => if j = 0 ∨ j = 3
  then raw7 j k σ - take03 k σ else raw7 j k σ

def residualRate (j : ℕ) : ℝ := if j = 0 ∨ j = 3
  then 4 * prob j - target03 else 4 * prob j

theorem forecast_remainder (j : ℕ) :
    Forecast (norm (remainder j)) (residualRate j) := by
  by_cases hj : j = 0 ∨ j = 3
  · have le : ∀ k σ, take03 k σ ≤ raw7 j k σ := by
      intro k σ
      rcases hj with rfl|rfl
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
    unfold remainder residualRate
    simpa only [ite_eq_left hj] using
      sub_raw (raw7_forecast j) forecast_take03 le
  · unfold remainder residualRate
    simpa only [ite_eq_right hj] using raw7_forecast j

/-- Complete aligned pairs in a run, skipping a possibly unmatched first
element if the preceding runs have odd total length. -/
def aligned (S X : Raw) : Raw := fun k σ => (X k σ - S k σ % 2) / 2
def start (j : ℕ) : Raw := fun k σ => 2 * take03 k σ + ∑ i ∈ range j, remainder i k σ
def same (j : ℕ) : Raw := aligned (start j) (remainder j)

theorem aligned_count (S X : Raw) (k : ℕ) (σ : Sample k) :
    aligned S X k σ = (S k σ + X k σ) / 2 - (S k σ + 1) / 2 := by
  unfold aligned
  omega

theorem forecast_aligned (S : Raw) {X : Raw} {x : ℝ} (h : Forecast (norm X) x) :
    Forecast (norm (aligned S X)) (x/2) := by
  rw [show x/2 = (1/2)*x by ring]
  apply deterministic_round (C := 32) (.scale _ h)
  intro k σ
  have hi : 2 * aligned S X k σ ≤ X k σ := by unfold aligned; omega
  have lo : X k σ ≤ 2 * aligned S X k σ + 2 := by unfold aligned; omega
  have hi' : (2:ℝ) * (aligned S X k σ : ℝ) ≤ X k σ := by exact_mod_cast hi
  have lo' : (X k σ : ℝ) ≤ 2 * (aligned S X k σ : ℝ) + 2 := by exact_mod_cast lo
  dsimp only [norm,units]
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem forecast_same (j : ℕ) :
    Forecast (norm (same j)) (residualRate j / 2) :=
  forecast_aligned _ (forecast_remainder j)

def capHeld : Raw := fun k _ => 2^k / 32
def held : Raw := fun k σ => min (same 2 k σ) (capHeld k σ)

theorem forecast_capHeld : Forecast (norm capHeld) 1 := by
  apply deterministic_round (C := 32) (.const 1)
  intro k σ
  have hi : 32 * capHeld k σ ≤ 2^k := by unfold capHeld; omega
  have lo : 2^k ≤ 32 * capHeld k σ + 32 := by unfold capHeld; omega
  have hi' : 32 * (capHeld k σ : ℝ) ≤ 2^k := by exact_mod_cast hi
  have lo' : (2:ℝ)^k ≤ 32 * (capHeld k σ : ℝ) + 32 := by exact_mod_cast lo
  dsimp only [norm,units]
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem forecast_held : Forecast (norm held) (16/21) := by
  have h := min_raw (forecast_same 2) forecast_capHeld
    (by norm_num [residualRate,prob_values.2.2.1])
  have eq : min (residualRate 2 / 2) 1 = 16 / 21 := by
    norm_num [residualRate,prob_values.2.2.1]
  rwa [eq] at h

/-- The six run rates used by the finite local calculation. Counts are
per 31-key group, so the entries sum to 2. -/
theorem forecast_pairs :
    Forecast (norm take03) (8*999/21000) ∧
    Forecast (norm (same 0)) (4/21000) ∧ Forecast (norm (same 1)) (2/21) ∧
    Forecast (norm (same 2)) (16/21) ∧ Forecast (norm (same 3)) (12/21 + 4/21000) ∧
    Forecast (norm (same 4)) (4/21) := by
  obtain ⟨p0,p1,p2,p3,p4⟩ := prob_values
  refine ⟨forecast_take03,?_,?_,?_,?_,?_⟩
  · convert forecast_same 0 using 1; norm_num [residualRate,target03,p0]
  · convert forecast_same 1 using 1; norm_num [residualRate,p1]
  · convert forecast_same 2 using 1; norm_num [residualRate,p2]
  · convert forecast_same 3 using 1; norm_num [residualRate,target03,p3]
  · convert forecast_same 4 using 1; norm_num [residualRate,p4]


theorem forecast_spill :
    Forecast (norm (fun k σ => same 2 k σ - held k σ)) 0 := by
  have h := sub_raw forecast_pairs.2.2.2.1 forecast_held
    (fun _ _ => min_le_left _ _)
  simpa only [sub_self] using h

/-- The count of paired sevens not accounted for by the six classes has
zero limiting mass. This includes pairs crossing run boundaries. -/
theorem forecast_strays :
    Forecast (fun k σ => 2 - norm take03 k σ - norm (same 0) k σ -
      norm (same 1) k σ - norm (same 2) k σ - norm (same 3) k σ -
      norm (same 4) k σ) 0 := by
  obtain ⟨a,b,c,d,e,f⟩ := forecast_pairs
  convert ((((((Forecast.const 2).sub a).sub b).sub c).sub d).sub e).sub f using 1
  norm_num

theorem held_average :
    Tendsto (fun k => avg (norm held k)) atTop (𝓝 (16/21)) :=
  forecast_held.tracks.mean

theorem early_saving_per_key :
    Tendsto (fun k => avg (fun σ => (1/(32*58)) * norm held k σ))
      atTop (𝓝 (1/2436)) := by
  have h := (Forecast.scale (1/(32*58)) forecast_held).tracks.mean
  norm_num at h ⊢
  exact h

/-!
The next layer is conditional on the forecast of its centred fluctuation.
For the 15-key fill, after choosing the winning seven, the 15 insertion
positions have multiplicities 1, 2, 4 and 8. In the first case the parent
direction survives. The old sibling triple has known leaves with probability
0, 1, 0, 1/2, 1 in the five seven-key types. Marks below use the actual
integer code of the 15-key block.
-/

def uCode (a b : ℕ) := 5 * min a b + max a b
def dCode (a b : ℕ) := 25 + 5*a + b

def slotRate (Z : ℕ → ℝ) (d j : ℕ) : ℝ :=
  (Z (dCode d j) + 2 * Z (uCode d j) +
    4 * Z (uCode (3+d) j) + 8 * Z (uCode (2+d) j)) / 15

def orientedRate (Z : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i = 0 ∨ i = 2 then slotRate Z 0 j
  else if i = 3 then (slotRate Z 0 j + slotRate Z 1 j) / 2
  else slotRate Z 1 j

def pairRate (Z : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (orientedRate Z i j + orientedRate Z j i) / 2

def predicted15 (Z : ℕ → ℝ) : Count := fun k σ =>
  pairRate Z 0 3 * norm take03 k σ +
  pairRate Z 0 0 * norm (same 0) k σ +
  pairRate Z 1 1 * norm (same 1) k σ +
  pairRate Z 2 2 * norm (fun k σ => same 2 k σ - held k σ) k σ +
  pairRate Z 3 3 * norm (same 3) k σ +
  pairRate Z 4 4 * norm (same 4) k σ

def rate15 (Z : ℕ → ℝ) : ℝ :=
  pairRate Z 0 3 * (8*999/21000) +
  pairRate Z 0 0 * (4/21000) +
  pairRate Z 1 1 * (2/21) +
  pairRate Z 3 3 * (12/21 + 4/21000) +
  pairRate Z 4 4 * (4/21)

theorem forecast_predicted15 (Z : ℕ → ℝ) : Forecast (predicted15 Z) (rate15 Z) := by
  obtain ⟨a,b,c,_,e,f⟩ := forecast_pairs
  have h := (((((a.scale (pairRate Z 0 3)).add (b.scale (pairRate Z 0 0))).add
    (c.scale (pairRate Z 1 1))).add (forecast_spill.scale (pairRate Z 2 2))).add
    (e.scale (pairRate Z 3 3))).add (f.scale (pairRate Z 4 4))
  simp only [mul_zero,add_zero] at h
  exact h

theorem forecast_ready15 (Z : ℕ → ℝ) {X : Count} (h : Update X (predicted15 Z)) :
    Forecast X (rate15 Z) :=
  .step (forecast_predicted15 Z) h

def hit (code j : ℕ) : ℝ := if j = code then 1 else 0

theorem ready_rates :
    rate15 (fun _ => 1) = 26/21 ∧
    rate15 (hit 13) = 9998/39375 ∧
    rate15 (hit 18) = 3667/13125 := by
  norm_num [rate15,pairRate,orientedRate,slotRate,dCode,uCode,hit]


/-- The two last codes in the greedy order are 18 and then 13. -/
structure Ready where
  total : Count
  c13 : Count
  c18 : Count
  allStep : Update total (predicted15 fun _ => 1)
  step13 : Update c13 (predicted15 (hit 13))
  step18 : Update c18 (predicted15 (hit 18))

namespace Ready

def others (r : Ready) : Count := fun k σ => r.total k σ - r.c13 k σ - r.c18 k σ
def first (r : Ready) : Count := fun k σ => min (norm held k σ) (r.others k σ)
def use18 (r : Ready) : Count :=
  fun k σ => min (norm held k σ - r.first k σ) (r.c18 k σ)
def use13 (r : Ready) : Count :=
  fun k σ => min (norm held k σ - r.first k σ - r.use18 k σ) (r.c13 k σ)
def left18 (r : Ready) : Count := fun k σ => r.c18 k σ - r.use18 k σ
def left13 (r : Ready) : Count := fun k σ => r.c13 k σ - r.use13 k σ
def mixed (r : Ready) : Count := fun k σ => min (r.left13 k σ) (r.left18 k σ)
def pair13 (r : Ready) : Count := fun k σ => (1/2) * (r.left13 k σ - r.mixed k σ)

theorem matching (r : Ready) :
    Forecast r.left13 (9998/39375) ∧ Forecast r.left18 (8752/39375) ∧
    Forecast r.mixed (8752/39375) ∧ Forecast r.pair13 (623/39375) ∧
    Forecast r.use13 0 ∧ Forecast (fun k σ => r.left18 k σ - r.mixed k σ) 0 ∧
    Forecast (fun k σ => r.others k σ - r.first k σ) 0 := by
  obtain ⟨eq,eq13,eq18⟩ := ready_rates
  have t := forecast_ready15 _ r.allStep
  have a := forecast_ready15 _ r.step13
  have b := forecast_ready15 _ r.step18
  rw [eq] at t
  rw [eq13] at a
  rw [eq18] at b
  have o : Forecast r.others (26/21 - 9998/39375 - 3667/13125) := (t.sub a).sub b
  have f : Forecast r.first (26/21 - 9998/39375 - 3667/13125) := by
    have h := forecast_held.minimum o (by norm_num)
    rw [min_eq_right (by norm_num)] at h
    exact h
  have u : Forecast r.use18 (16/21 - (26/21 - 9998/39375 - 3667/13125)) := by
    have h := (forecast_held.sub f).minimum b (by norm_num)
    rw [min_eq_left (by norm_num)] at h
    exact h
  have v : Forecast r.use13 0 := by
    have h := ((forecast_held.sub f).sub u).minimum a (by norm_num)
    rw [sub_self,min_eq_left (by norm_num)] at h
    exact h
  have l13 : Forecast r.left13 (9998/39375) := by
    have h := a.sub v
    rw [sub_zero] at h
    exact h
  have l18 : Forecast r.left18 (8752/39375) := by
    unfold left18
    convert b.sub u using 1
    norm_num
  have m : Forecast r.mixed (8752/39375) := by
    have h := l13.minimum l18 (by norm_num)
    rw [min_eq_right (by norm_num)] at h
    exact h
  refine ⟨l13,l18,m,?_,v,?_,?_⟩
  · unfold pair13
    convert (l13.sub m).scale (1/2) using 1
    norm_num
  · simpa only [sub_self] using l18.sub m
  · simpa only [sub_self] using o.sub f

end Ready
end
end HeapBounds.Inventory.Lower

#print axioms HeapBounds.Inventory.Lower.disjoint_cross
#print axioms HeapBounds.Inventory.Lower.prob_values
#print axioms HeapBounds.Inventory.Lower.localCost_average
#print axioms HeapBounds.Inventory.Lower.seven_forecast
#print axioms HeapBounds.Inventory.Lower.forecast_pairs
#print axioms HeapBounds.Inventory.Lower.forecast_spill
#print axioms HeapBounds.Inventory.Lower.held_average
#print axioms HeapBounds.Inventory.Lower.early_saving_per_key
#print axioms HeapBounds.Inventory.Lower.Ready.matching

