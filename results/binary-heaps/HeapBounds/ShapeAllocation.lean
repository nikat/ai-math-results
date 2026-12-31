import HeapBounds.ShapeForest

/-!
# Proportional placement with exact integer margins

Every fractional cell is rounded down. The free capacities and the
unassigned copies can then be matched in any fixed order. The estimate
on the cost model holds for every such matching.
-/
namespace HeapBounds.Allocation
open Finset Forest SideRouting Terminal ShapeCost Truncation.Routing
noncomputable section
set_option maxHeartbeats 2200000
set_option Elab.async false

variable {ι : Type} [Fintype ι]

private theorem subtract {α : Type} (S : Finset α) (f g : α → ℕ)
    (h : ∀ i ∈ S, g i ≤ f i) :
    ∑ i ∈ S, (f i-g i) = ∑ i ∈ S, f i - ∑ i ∈ S, g i := by
  have e : ∑ i ∈ S, (f i-g i) + ∑ i ∈ S, g i = ∑ i ∈ S, f i := by
    rw [←sum_add_distrib]
    exact sum_congr rfl fun i hi => Nat.sub_add_cancel (h i hi)
  omega

/-- Match one slot to one available copy at each step. -/
theorem transport (S : Finset ℕ) (r : ℕ → ℕ) (c : ι → ℕ)
    (h : ∑ i ∈ S, r i = ∑ z, c z) :
    ∃ t : ℕ → ι → ℕ, (∀ i ∈ S, ∑ z, t i z = r i) ∧ (∀ z, ∑ i ∈ S, t i z = c z) := by
  classical
  generalize e : ∑ z, c z = n at *
  induction n generalizing r c with
  | zero =>
    refine ⟨fun _ _ => 0,fun i hi => ?_,fun z => ?_⟩
    · have t := single_le_sum (f:=r) (fun _ _ => Nat.zero_le _) hi
      simp only [sum_const_zero]
      omega
    · have t := single_le_sum (f:=c) (fun _ _ => Nat.zero_le _) (mem_univ z)
      simp only [sum_const_zero]
      omega
  | succ n ih =>
    obtain ⟨i,hi,ri⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ j ∈ S, r j ≠ 0 by omega)
    obtain ⟨z,_,cz⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ y, c y ≠ 0 by omega)
    let a (j : ℕ) := if j=i then 1 else 0
    let b (y : ι) := if y=z then 1 else 0
    have l (j : ℕ) : a j ≤ r j := by unfold a; split <;> grind
    have u (y : ι) : b y ≤ c y := by unfold b; split <;> grind
    have p : ∑ j ∈ S, a j = 1 := by simp [a,hi]
    have q : ∑ y, b y = 1 := by simp [b]
    have v : ∑ j ∈ S, (r j-a j) = n := by
      rw [subtract S r a (fun j _ => l j),p]
      omega
    have w : ∑ y, (c y-b y) = n := by
      rw [subtract univ c b (fun y _ => u y),q]
      omega
    obtain ⟨t,fr,fc⟩ := ih (fun j => r j-a j) (fun y => c y-b y) w v
    refine ⟨fun j y => t j y+a j*b y,fun j hj => ?_,fun y => ?_⟩
    · rw [sum_add_distrib,fr j hj,←mul_sum,q,mul_one,Nat.sub_add_cancel (l j)]
    · rw [sum_add_distrib,fc,←sum_mul,p,one_mul,Nat.sub_add_cancel (u y)]

/-- Relative frequencies in a nonempty inventory. -/
def frequencies (c : ι → ℕ) (z : ι) : ℝ := c z / (∑ y, c y : ℕ)

theorem normalized (c : ι → ℕ) (p : 0 < ∑ z, c z) :
    Forest.Law (frequencies c) := by
  have v : (0:ℝ) < (∑ z, c z : ℕ) := by exact_mod_cast p
  refine ⟨fun z => by unfold frequencies; positivity,?_⟩
  unfold frequencies
  simp_rw [div_eq_mul_inv]
  rw [←sum_mul,←Nat.cast_sum,mul_inv_cancel₀ v.ne']

def quota (r : ℕ → ℕ) (p : ι → ℝ) (i : ℕ) (z : ι) : ℕ :=
  ⌊r i * p z⌋₊

structure Rounded (S : Finset ℕ) (r : ℕ → ℕ) (c : ι → ℕ) (t : ℕ → ι → ℕ) : Prop where
  row : ∀ i ∈ S, ∑ z, t i z = r i
  col : ∀ z, ∑ i ∈ S, t i z = c z
  lower : ∀ i ∈ S, ∀ z, quota r (frequencies c) i z ≤ t i z

theorem round (S : Finset ℕ) (r : ℕ → ℕ) (c : ι → ℕ) (pos : 0 < ∑ z, c z)
    (h : ∑ i ∈ S, r i = ∑ z, c z) :
    ∃ t, Rounded S r c t := by
  let p := frequencies c
  let f := quota r p
  have u := normalized c pos
  have b (i z) : (f i z:ℝ) ≤ r i * p z :=
    Nat.floor_le (mul_nonneg (by positivity) (u.pos z))
  have R (i) : ∑ z, f i z ≤ r i := by
    have e : ∑ z, (f i z:ℝ) ≤ (r i:ℝ) :=
      calc
        _ ≤ ∑ z, r i * p z := sum_le_sum fun z _ => b i z
        _ = r i := by rw [←mul_sum,show ∑ z, p z = 1 from u.mass,mul_one]
    exact_mod_cast e
  have C (z) : ∑ i ∈ S, f i z ≤ c z := by
    have v : (0:ℝ) < (∑ z, c z : ℕ) := by exact_mod_cast pos
    have e : ∑ i ∈ S, (f i z:ℝ) ≤ (c z:ℝ) :=
      calc
        _ ≤ ∑ i ∈ S, r i * p z := sum_le_sum fun i _ => b i z
        _ = c z := by
          rw [←sum_mul,←Nat.cast_sum,h]
          unfold p frequencies
          field_simp
    exact_mod_cast e
  have d : ∑ i ∈ S, (r i-∑ z, f i z) = ∑ z, (c z-∑ i ∈ S, f i z) := by
    rw [subtract S r _ (fun i _ => R i),subtract univ c _ (fun z _ => C z),h,
      sum_comm (s:=S)]
  obtain ⟨g,gr,gc⟩ := transport S _ _ d
  refine ⟨fun i z => f i z+g i z,fun i hi => ?_,fun z => ?_,fun i _ z => ?_⟩
  · rw [sum_add_distrib,gr i hi,Nat.add_sub_of_le (R i)]
  · rw [sum_add_distrib,gc,Nat.add_sub_of_le (C z)]
  · exact Nat.le_add_right _ _

/-- Every row has zero total discrepancy and each deficit is below one.
    Thus its sum of absolute discrepancies is at most twice the number
    of columns. No entrywise upper quota is required. -/
theorem discrepancy {S : Finset ℕ} {r : ℕ → ℕ} {c : ι → ℕ} {t : ℕ → ι → ℕ}
    (z : Rounded S r c t) (pos : 0 < ∑ y, c y) (i : ℕ) (hi : i ∈ S) :
    ∑ y, |(t i y:ℝ) - r i*frequencies c y| ≤ 2*Fintype.card ι := by
  have x (y) : |(t i y:ℝ) - r i*frequencies c y| ≤
      (t i y:ℝ) - r i*frequencies c y + 2 := by
    have p : (quota r (frequencies c) i y:ℝ) ≤ t i y := by exact_mod_cast z.lower i hi y
    have q : r i*frequencies c y < (quota r (frequencies c) i y:ℝ)+1 :=
      Nat.lt_floor_add_one _
    rw [abs_le]; constructor <;> linarith only [p,q]
  apply (sum_le_sum (s:=univ) (fun y _ => x y)).trans
  rw [sum_add_distrib,sum_sub_distrib,←Nat.cast_sum,z.row i hi,←mul_sum,
    (normalized c pos).mass,sum_const,card_univ,nsmul_eq_mul]
  linarith

def slots (m j : ℕ) := 2^depth m j

theorem slots_pos (m j : ℕ) : 0 < slots m j := by unfold slots; positivity

def laws (t : ℕ → ι → ℕ) (j : ℕ) := frequencies (t j)

def allowance (ι : Type) [Fintype ι] := (2:ℝ)*Fintype.card ι

theorem scale {m s : ℕ} {c : ι → ℕ} {t : ℕ → ι → ℕ}
    (z : Rounded (range s) (slots m) c t) {j : ℕ} (hj : j < s) (y : ι) :
    (2:ℝ)^depth m j * laws t j y = t j y := by
  rw [laws,frequencies,z.row _ (mem_range.mpr hj),slots,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem placement {m s : ℕ} {c : ι → ℕ} {t : ℕ → ι → ℕ}
    (z : Rounded (range s) (slots m) c t) (pos : 0 < ∑ y, c y) :
    Placement m s (allowance ι) (frequencies c) (laws t) where
  common := normalized _ pos
  nonneg := by unfold allowance; positivity
  side := by
    intro j hj
    exact normalized (t j) (by rw [z.row j (mem_range.mpr hj)]; exact slots_pos m j)
  diff := by
    intro j hj
    have b := discrepancy z pos j (mem_range.mpr hj)
    rw [half,div_pow,one_pow,←div_eq_mul_one_div,le_div_iff₀ (by positivity),sum_mul]
    apply le_trans _ b
    apply sum_le_sum
    intro y _
    rw [slots,Nat.cast_pow,Nat.cast_ofNat,mul_comm,
      ←abs_of_pos (by positivity : (0:ℝ)<2^depth m j),←abs_mul,mul_sub,scale z hj,
      abs_of_pos (by positivity : (0:ℝ)<2^depth m j)]

/-- Each type pays its constant once, regardless of the slot assignment. -/
theorem base_eq {m s : ℕ} {counts : ι → ℕ} {t : ℕ → ι → ℕ}
    (z : Rounded (range s) (slots m) counts t) (c : ι → ℝ) :
    base c m s (laws t) = ∑ y, (counts y:ℝ)*c y := by
  unfold base average
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [←z.col y,Nat.cast_sum,sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [←mul_assoc,scale z (mem_range.mp hj)]

theorem positive {m s : ℕ} (hs : 0 < s) : 0 < blocks m s :=
  (slots_pos m 0).trans_le
    (single_le_sum (f:=slots m) (fun _ _ => Nat.zero_le _) (mem_range.mpr hs))

theorem exists_rounded {m s : ℕ} {counts : ι → ℕ} (hs : 0 < s)
    (h : ∑ y, counts y = blocks m s) :
    ∃ t, Rounded (range s) (slots m) counts t :=
  Allocation.round _ _ _ (h.symm ▸ positive (m:=m) hs) h.symm

/-- Uniform in the shape, the inventory and the fixed-order filling of
    the remaining slots. No probabilistic claim on the counts is used. -/
theorem conditional {f : ι → Pay} {L : ℝ} {a c : ι → ℝ} {k : ℕ} (u : Prices f L a c k)
    (hl : 0 ≤ L) {m s : ℕ} (le : s ≤ k)
    {counts : ι → ℕ} (hs : 0 < s) (h : ∑ y, counts y = blocks m s)
    {t : ℕ → ι → ℕ} (z : Rounded (range s) (slots m) counts t) :
    |charge f m s (laws t) - (blocks m s*index k+∑ y, (counts y:ℝ)*c y) +
      correction m (s+9)| ≤ budget L (allowance ι) := by
  rw [←base_eq z]
  exact Forest.total_bound u hl le (placement z (h.symm ▸ positive (m:=m) hs))

theorem forest {f : ι → Pay} {L : ℝ} (hl : 0 ≤ L) (hf : ∀ z, Lipschitz (f z) L)
    (k m s : ℕ) (le : s ≤ k) (counts : ι → ℕ) (hs : 0 < s)
    (h : ∑ y, counts y = blocks m s) :
    (∃ t, Rounded (range s) (slots m) counts t) ∧
      ∀ t, Rounded (range s) (slots m) counts t →
      |charge f m s (laws t) - (blocks m s*index k+∑ y, (counts y:ℝ)*centered (f y) k) +
        correction m (s+9)| ≤ budget L (allowance ι) :=
  ⟨exists_rounded hs h,fun _ z => conditional (prices hf k) hl le hs h z⟩

#print axioms transport
#print axioms Allocation.round
#print axioms discrepancy
#print axioms placement
#print axioms base_eq
#print axioms conditional
#print axioms forest

end
end HeapBounds.Allocation
