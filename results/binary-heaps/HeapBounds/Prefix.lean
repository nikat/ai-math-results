import HeapBounds.Guard
import HeapBounds.Truncation

/-!
# Summation over signed word prefixes and truncation

Collect all contributions to each nonempty prefix before comparing its
absolute coefficient with 10^(-11). The population and normalization
factors are applied only after this comparison. Bounds on individual
price increments and on the total omitted variation are separate inputs.
-/

namespace HeapBounds.Guard.Prefix
open Law Finset
open scoped Classical
noncomputable section

def prefixes (w : Word) : Finset Word := w.inits.toFinset.erase []

@[simp] theorem mem_prefixes {w v : Word} :
    v ∈ prefixes w ↔ v ≠ [] ∧ v <+: w := by
  simp only [prefixes, mem_erase, List.mem_toFinset, List.mem_inits]

/-- Differences are indexed by their longer word. -/
def delta (f : Price) (v : Word) := f v - f v.dropLast

theorem telescope (f : Price) (w : Word) :
    ∑ v ∈ prefixes w, delta f v = f w - f [] := by
  induction w using List.reverseRecOn with
  | nil => simp [prefixes]
  | append_singleton w a ih =>
    have eq : prefixes (w ++ [a]) = insert (w ++ [a]) (prefixes w) := by
      have ne : w ++ [a] ≠ [] := by simp
      unfold prefixes
      rw [List.inits_append]
      change (w.inits ++ [w ++ [a]]).toFinset.erase [] = _
      rw [List.toFinset_append]
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        union_singleton, erase_insert_of_ne ne]
    have fresh : w ++ [a] ∉ prefixes w := by
      intro h
      have hl := (mem_prefixes.mp h).2.length_le
      simp at hl
    rw [eq, sum_insert fresh, ih]
    simp [delta]

/-- Duplicate atoms have a single prefix support, but all of their signed
weights enter the collected coefficient below. -/
def support (d : Law Word) : Finset Word :=
  d.toFinset.biUnion (fun e => prefixes e.2)

theorem mem_support {d : Law Word} {v : Word} :
    v ∈ support d ↔ ∃ e ∈ d, v ≠ [] ∧ v <+: e.2 := by
  simp only [support, mem_biUnion, List.mem_toFinset, mem_prefixes]

def coeff (d : Law Word) (v : Word) : ℝ :=
  eval d (fun w => if v <+: w then 1 else 0)

private theorem on_support (S : Finset Word) (w : Word) (f : Price)
    (incl : prefixes w ⊆ S) (ne : [] ∉ S) :
    ∑ v ∈ S, (if v <+: w then (1:ℝ) else 0) * delta f v = f w - f [] := by
  have eq : S.filter (fun v => v <+: w) = prefixes w := by
    ext v
    rw [mem_filter]
    exact ⟨fun h => mem_prefixes.mpr ⟨fun e => ne (e ▸ h.1),h.2⟩,
      fun h => ⟨incl h,(mem_prefixes.mp h).2⟩⟩
  rw [← telescope f w, ← eq, sum_filter]
  simp only [ite_mul, one_mul, zero_mul]

private theorem eval_aux (S : Finset Word) (f : Price) (ne : [] ∉ S) (d : Law Word)
    (hs : ∀ e ∈ d, prefixes e.2 ⊆ S) :
    eval d f = mass d * f [] + ∑ v ∈ S, coeff d v * delta f v := by
  induction d with
  | nil => simp [mass, coeff]
  | cons e d ih =>
    rcases e with ⟨r,w⟩
    have sub : prefixes w ⊆ S := hs (r,w) (by simp)
    have htail := ih (fun e he => hs e (List.mem_cons_of_mem _ he))
    have single := on_support S w f sub ne
    rw [eval_cons, htail]
    simp only [coeff, mass, eval_cons, mul_one, add_mul, sum_add_distrib] at *
    have h := congrArg (fun x : ℝ => r * x) single
    simp only [mul_sum, ← mul_assoc] at h
    linarith only [h]

theorem eval_expansion (d : Law Word) (f : Price) :
    eval d f = mass d * f [] + ∑ v ∈ support d, coeff d v * delta f v := by
  apply eval_aux
  · simp [mem_support]
  · intro e he v hv
    exact mem_support.mpr ⟨e,he,mem_prefixes.mp hv⟩

theorem eval_zero {d : Law Word} (z : mass d = 0) (f : Price) :
    eval d f = ∑ v ∈ support d, coeff d v * (f v - f v.dropLast) := by
  rw [eval_expansion,z,zero_mul,zero_add]
  rfl

/-- The coefficient is exactly the total signed weight of words extending
the prefix, including all copies of a repeated word. -/
theorem coeff_eq_mass (d : Law Word) (v : Word) :
    coeff d v = mass (d.filter (fun e => decide (v <+: e.2))) := by
  unfold coeff mass
  induction d with
  | nil => simp
  | cons e d ih =>
    rcases e with ⟨r,w⟩
    by_cases h : v <+: w <;> simp [h, ih]

def small (d : Law Word) : Finset Word :=
  (support d).filter fun v => |coeff d v| < 1 / 10^11

def kept (d : Law Word) : Finset Word :=
  (support d).filter fun v => 1 / 10^11 ≤ |coeff d v|

def clipped (d : Law Word) (f : Price) : ℝ :=
  ∑ v ∈ kept d, coeff d v * delta f v

def variation (d : Law Word) : ℝ :=
  ∑ v ∈ small d, |coeff d v|

theorem split {d : Law Word} (z : mass d = 0) (f : Price) :
    eval d f - clipped d f = ∑ v ∈ small d, coeff d v * delta f v := by
  have e := sum_filter_add_sum_filter_not (support d)
    (fun v => |coeff d v| < 1 / 10^11) (fun v => coeff d v * delta f v)
  simp only [not_lt] at e
  rw [eval_expansion, z, zero_mul, zero_add, ← e, clipped, kept, add_sub_cancel_right]
  rfl

/-- Only the omitted increments require a bound. -/
def Bounded (d : Law Word) (f : Price) : Prop :=
  ∀ v ∈ small d, |delta f v| ≤ 274

theorem bounded_of_costs {d : Law Word} {f : Price}
    (costs : ∀ v ∈ small d, ∃ visit before after : ℝ,
      visit ∈ Set.Icc (0:ℝ) 22 ∧ before ∈ Set.Icc (0:ℝ) 252 ∧
      after ∈ Set.Icc (0:ℝ) 252 ∧ f v - f v.dropLast = visit + after - before) :
    Bounded d f := by
  intro v hv
  obtain ⟨x,y,t,hx,hy,ht,he⟩ := costs v hv
  rw [delta,he]
  exact Truncation.prefix_charge hx hy ht

theorem clip_error {d : Law Word} (z : mass d = 0) {f : Price} (hf : Bounded d f) :
    |eval d f - clipped d f| ≤ variation d * 274 := by
  rw [split z,variation,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro v hv
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hf v hv) (abs_nonneg _)

/-- A row corresponds to one invocation of price in the numerical
audit. Its signed multiplier includes the population and normalization
factors. Different rows may use the same word law with different costs. -/
structure Row where
  law : Law Word
  pay : Price
  factor : ℝ
  zero : mass law = 0
  bounded : Bounded law pay

def Row.full (r : Row) := r.factor * eval r.law r.pay
def Row.retain (r : Row) := r.factor * clipped r.law r.pay
def Row.loss (r : Row) := |r.factor| * variation r.law

section Collection

variable {ι : Type} [Fintype ι] (rows : ι → Row)

/-- The filter is applied separately in every row. -/
abbrev Slot := Σ i : ι, ↥(small (rows i).law)

def weight (s : Slot rows) : ℝ := (rows s.1).factor * coeff (rows s.1).law s.2
def increment (s : Slot rows) : ℝ := delta (rows s.1).pay s.2

theorem sum_weights :
    ∑ s : Slot rows, |weight rows s| = ∑ i, (rows i).loss := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  simp only [weight,abs_mul,Row.loss,variation,mul_sum]
  exact sum_coe_sort _ (fun v => |(rows i).factor| * |coeff (rows i).law v|)

theorem sum_differences :
    ∑ s : Slot rows, weight rows s * increment rows s =
      (∑ i, (rows i).full) - ∑ i, (rows i).retain := by
  rw [Fintype.sum_sigma,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [Row.full,Row.retain,← mul_sub,split (rows i).zero,mul_sum]
  simp only [weight,increment,mul_assoc]
  exact sum_coe_sort _ (fun v =>
    (rows i).factor * (coeff (rows i).law v * delta (rows i).pay v))

variable {cap : ℝ} (hv : ∑ i, (rows i).loss ≤ cap / 10^28)

/-- Flatten the actual omitted prefixes into the index type required by
the truncation ledger. No bound on the number of rows is required. -/
def omitted : Truncation.Omitted cap where
  size := Fintype.card (Slot rows)
  weight i := weight rows ((Fintype.equivFin (Slot rows)).symm i)
  delta i := increment rows ((Fintype.equivFin (Slot rows)).symm i)
  charge i := by
    let s := (Fintype.equivFin (Slot rows)).symm i
    exact (rows s.1).bounded s.2 s.2.property
  variation := by
    rw [Equiv.sum_comp (Fintype.equivFin (Slot rows)).symm (fun s => |weight rows s|),
      sum_weights]
    exact hv

theorem omitted_value :
    (omitted rows hv).value = (∑ i, (rows i).full) - ∑ i, (rows i).retain := by
  unfold Truncation.Omitted.value omitted
  exact ((Fintype.equivFin (Slot rows)).symm.sum_comp
    (fun s => weight rows s * increment rows s)).trans (sum_differences rows)

/-- A fixed top charge may be added to both sides. This is the sign
convention used by Truncation.Change.center. -/
theorem center (top : ℝ) :
    top + (∑ i, (rows i).full) - (omitted rows hv).value =
      top + ∑ i, (rows i).retain := by
  rw [omitted_value]
  ring

include hv in
theorem center_error (top : ℝ) :
    |(top + ∑ i, (rows i).full) - (top + ∑ i, (rows i).retain)| ≤
      cap / 10^28 * 274 := by
  rw [add_sub_add_left_eq_sub, ← omitted_value rows hv]
  exact (omitted rows hv).error

end Collection

section GuardPrices

variable {m : ℕ} (hm : 1 < m) (p : Phase) (π : Law Word)

include hm in
theorem childLaw_expansion (side : Bool) (f : Price) :
    eval (childLaw m p π side) f = ∑ v ∈ support (childLaw m p π side),
      coeff (childLaw m p π side) v * (f v - f v.dropLast) :=
  eval_zero (childLaw_mass hm p π side) f

/-- One row for each physical side, for a signed multiplier a. -/
def childRows (f g : Price) (a : ℝ)
    (hf : Bounded (childLaw m p π false) f) (hg : Bounded (childLaw m p π true) g) :
    Bool → Row
  | false => ⟨childLaw m p π false, f, a, childLaw_mass hm p π false, hf⟩
  | true => ⟨childLaw m p π true, g, a, childLaw_mass hm p π true, hg⟩

def clippedChange (m : ℕ) (p : Phase) (π : Law Word) (f g : Price) : ℝ :=
  rootPrice m p π + clipped (childLaw m p π false) f + clipped (childLaw m p π true) g

include hm in
theorem change_error {f g : Price}
    (hf : Bounded (childLaw m p π false) f) (hg : Bounded (childLaw m p π true) g) :
    |priceChange m p π f g - clippedChange m p π f g| ≤
      (variation (childLaw m p π false) + variation (childLaw m p π true)) * 274 := by
  rw [(marginal_prices hm p π).2.2 f g,clippedChange,add_mul]
  rw [show ∀ a b c d e : ℝ, a + b + c - (a + d + e) = (b-d) + (c-e) by
    intros
    ring]
  exact (abs_add_le _ _).trans (add_le_add (clip_error (childLaw_mass hm _ _ _) hf)
    (clip_error (childLaw_mass hm _ _ _) hg))

include hm in
/-- Specialization to the two child prices of a guard, including a
possible negative multiplier and either formation or first visit. -/
theorem change_certificate {f g : Price} (a : ℝ) {cap : ℝ}
    (hf : Bounded (childLaw m p π false) f) (hg : Bounded (childLaw m p π true) g)
    (hv : |a| * (variation (childLaw m p π false) + variation (childLaw m p π true)) ≤
      cap / 10^28) :
    ∃ o : Truncation.Omitted cap,
      a * priceChange m p π f g - o.value = a * clippedChange m p π f g ∧
      |a * priceChange m p π f g - a * clippedChange m p π f g| ≤ cap / 10^28 * 274 := by
  let rows := childRows hm p π f g a hf hg
  have bound : ∑ i, (rows i).loss ≤ cap / 10^28 := by
    rw [Fintype.sum_bool,add_comm]
    rw [mul_add] at hv
    exact hv
  let o := omitted rows bound
  have eq : a * priceChange m p π f g - o.value = a * clippedChange m p π f g := by
    rw [(marginal_prices hm p π).2.2 f g,clippedChange]
    dsimp only [o]
    rw [omitted_value, Fintype.sum_bool, Fintype.sum_bool]
    simp only [rows, childRows, Row.full, Row.retain]
    ring
  refine ⟨o,eq,?_⟩
  rw [← eq,sub_sub_cancel]
  exact o.error

end GuardPrices

/-! Replacing a list by a sparse table can remove zero-weight words and
with them some prefixes. Such a change preserves both computed quantities
whenever all nonempty prefix coefficients agree. -/

theorem coeff_zero_of_absent {d : Law Word} {v : Word}
    (hv : v ≠ []) (ha : v ∉ support d) : coeff d v = 0 := by
  rw [coeff_eq_mass]
  have he : d.filter (fun e => decide (v <+: e.2)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨h₁,h₂⟩ := List.mem_filter.mp he
    exact ha (mem_support.mpr ⟨e,h₁,hv,of_decide_eq_true h₂⟩)
  simp [he,mass]

private theorem extend_sum (d : Law Word) (S : Finset Word)
    (h : support d ⊆ S) (hn : [] ∉ S) (k : Word → ℝ → ℝ) (hz : ∀ v, k v 0 = 0) :
    ∑ v ∈ support d, k v (coeff d v) = ∑ v ∈ S, k v (coeff d v) := by
  apply sum_subset h
  intro v hv ha
  rw [coeff_zero_of_absent (fun e => hn (e ▸ hv)) ha,hz]

private theorem sum_coeff_congr {d e : Law Word}
    (h : ∀ v : Word, v ≠ [] → coeff d v = coeff e v)
    (k : Word → ℝ → ℝ) (hz : ∀ v, k v 0 = 0) :
    ∑ v ∈ support d, k v (coeff d v) = ∑ v ∈ support e, k v (coeff e v) := by
  have hn : [] ∉ support d ∪ support e := by simp [mem_support]
  rw [extend_sum d _ subset_union_left hn k hz,extend_sum e _ subset_union_right hn k hz]
  apply sum_congr rfl
  intro v hv
  rw [h v (fun e => hn (e ▸ hv))]

theorem clipped_congr {d e : Law Word} (h : ∀ v : Word, v ≠ [] → coeff d v = coeff e v)
    (f : Price) : clipped d f = clipped e f := by
  unfold clipped kept
  rw [sum_filter,sum_filter]
  exact sum_coeff_congr h
    (fun v x => if 1 / 10^11 ≤ |x| then x * delta f v else 0) (by simp)

theorem variation_congr {d e : Law Word} (h : ∀ v : Word, v ≠ [] → coeff d v = coeff e v) :
    variation d = variation e := by
  unfold variation small
  rw [sum_filter,sum_filter]
  exact sum_coeff_congr h
    (fun _ x => if |x| < 1 / 10^11 then |x| else 0) (by simp)

end
end HeapBounds.Guard.Prefix

