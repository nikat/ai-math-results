import HeapBounds.Prices31

/-!
# Visit costs from the actual seven-key comparison paths

Ranks start at zero from the bottom. A fresh key at insertion position x
beats each original rank below x. Positions 0 through 6 are the seven
low slots. Position 7 is the high slot. All identities are finite sums
on the original seven-key rank permutations.
-/

namespace HeapBounds.Inventory.Lower.ThirtyOne.SevenPrices
open HeapBounds.Seven HeapBounds.Seven.Path Fifteen Fifteen.Allocation Finset
open scoped Classical
noncomputable section

/-- The other triple, after choosing the direction at the seven root. -/
def sibling (b : Block) : Triple := if winner b then b.other else b.first

/-- The first leaf tested in the delayed rule is in physical order.
On a directed triple this is also the larger leaf. -/
def tested (b : Block) (delay : Bool) : ℕ :=
  if delay then (Seven.Path.selected b).first else leaf b

def hasOrder (b : Block) := (Seven.Path.selected b).known.toNat

/-- Actual path length, including the root test whenever the free key
beats the triple root. The delayed rule skips the leaf comparison. -/
def comparisons (b : Block) (delay : Bool) (x : ℕ) : ℕ :=
  (!b.known).toNat + (if delay then 0 else (!(Seven.Path.selected b).known).toNat) +
    1 + if tested b delay < x then
      1 + (if (Seven.Path.selected b).root < x then 1 else 0)
    else 0

/-- In the absence of delay the formula counts precisely the tests of
the ordinary seven-key routine used to fill a fifteen. -/
theorem ordinary_comparisons (b : Block) (x : ℕ) :
    comparisons b false x = descendCharge x b := by
  have eq (d : Bool) (t u : Triple) :
      (!d).toNat + (!t.known).toNat + 1 +
        (if (if t.known || decide (t.first > t.other) then t.first else t.other) < x
         then 1 + (if t.root < x then 1 else 0) else 0) =
      (!d).toNat + ((descend x t u).comparisons - 5) + (descend x t u).known.toNat := by
    unfold descend
    dsimp only
    simp only [gt_iff_lt]
    split_ifs <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega
  exact eq b.known (Seven.Path.selected b) (sibling b)

/-- During an ordinary low visit this is the threshold for the free key
to beat both the winning leaf and the untouched triple root. -/
def threshold (b : Block) : ℕ := max (leaf b) (sibling b).root

def extra (m : ℕ) (f : Bool) : ℕ × ℕ :=
  (((sample m f).map (fun b => (Seven.Path.selected b).first)).sum,
    ((sample m f).map threshold).sum)

def extras := (List.range 8).map fun m => (extra m false,extra m true)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 18000000 in
theorem extra_table : extras =
    [((1920,3840),(1920,3840)),((1440,1920),(960,1920)),
     ((960,1920),(1440,1920)),((720,960),(720,960)),
     ((0,0),(0,0)),((0,0),(0,0)),((0,0),(1440,1920)),((0,0),(720,960))] := by
  decide +kernel

def bit (a : Marks) (f : Bool) : ℕ := (if f then a.fst else a.snd).toNat

theorem extra_read (a : Marks) :
    pair extras (encodeFlags a) =
      (extra (encodeFlags a) false,extra (encodeFlags a) true) := by
  rw [pair,extras,List.getElem?_map,List.getElem?_range (flag_bound a)]
  rfl

private theorem projections {x : ℕ × ℕ} {p q : ℕ} (h : x = (p,q)) :
    p = x.1 ∧ q = x.2 := by rw [h]; exact ⟨rfl,rfl⟩

theorem moments_per_side (a : Marks) (f : Bool) :
    (∑ w ∈ family a f, leaf (sevenBlock w)) = (family a f).card * 3 ∧
    (∑ w ∈ family a f, (Seven.Path.selected (sevenBlock w)).first) =
      (family a f).card * (2 + bit a f) ∧
    (∑ w ∈ family a f, threshold (sevenBlock w)) = (family a f).card * 4 := by
  have h := pair_read a
  have e := extra_read a
  rw [moments_table,read_moments,read_moments] at h
  rw [extra_table] at e
  rw [family_sums a f (fun b => (Seven.Path.selected b).first),family_sums a f threshold]
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  change _ = ((family a false).card,_) at h1
  change _ = ((family a true).card,_) at h2
  unfold extra at e1 e2
  dsimp only at e1 e2
  cases f
  · rw [(projections h1).1,(projections h1).2,(projections e1).1,(projections e1).2]
    rcases a with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> decide
  · rw [(projections h2).1,(projections h2).2,(projections e2).1,(projections e2).2]
    rcases a with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> decide

def region (a : Marks) := univ.filter fun w : Ranks 7 => marks (sevenBlock w) = a

theorem split_region (a : Marks) (g : Ranks 7 → ℝ) :
    (∑ w ∈ region a, g w) = (∑ w ∈ family a false, g w) + ∑ w ∈ family a true, g w := by
  simp only [region,family,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  cases h : winner (sevenBlock w) <;> simp

theorem size_region (a : Marks) :
    ((region a).card : ℝ) = (family a false).card + (family a true).card := by
  simpa using split_region a (fun _ => 1)

theorem order_side (a : Marks) (f : Bool) :
    (∑ w ∈ family a f, (hasOrder (sevenBlock w) : ℝ)) =
      (family a f).card * (bit a f : ℝ) := by
  have h (w : Ranks 7) (hw : w ∈ family a f) :
      (hasOrder (sevenBlock w) : ℝ) = (bit a f : ℝ) := by
    obtain ⟨hm,he⟩ := (mem_filter.mp hw).2
    rw [← hm,← he,hasOrder,Seven.Path.selected]
    unfold bit marks
    dsimp only
    split <;> rfl
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul]

theorem known_sum (a : Marks) :
    (∑ w ∈ region a, (hasOrder (sevenBlock w) : ℝ)) =
      (region a).card * known a.index := by
  rw [split_region,size_region,order_side,order_side]
  have h := pair_read a
  rw [moments_table,read_moments,read_moments] at h
  have l := congrArg Prod.fst h
  have r := congrArg Prod.snd h
  dsimp only at l r
  rw [(projections l).1,(projections r).1]
  rcases a with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;>
    norm_num [bit,known,Marks.index,encodeFlags,pair]

theorem test_sum (a : Marks) (delay : Bool) :
    (∑ w ∈ region a, (tested (sevenBlock w) delay : ℝ)) =
      (region a).card * (if delay then 2 + known a.index else 3) := by
  cases delay
  · rw [split_region,size_region]
    simp only [tested,Bool.false_eq_true,ite_false,← Nat.cast_sum,
      (moments_per_side a false).1,(moments_per_side a true).1]
    push_cast
    ring
  · simp only [tested,ite_true]
    rw [mul_add,← known_sum,split_region,split_region,size_region,order_side,order_side]
    simp only [← Nat.cast_sum,(moments_per_side a false).2.1,(moments_per_side a true).2.1]
    push_cast
    ring

theorem threshold_sum (a : Marks) :
    (∑ w ∈ region a, (threshold (sevenBlock w) : ℝ)) = (region a).card * 4 := by
  rw [split_region,size_region]
  simp only [← Nat.cast_sum,(moments_per_side a false).2.2,(moments_per_side a true).2.2]
  push_cast
  ring

theorem test_le (w : Ranks 7) (delay : Bool) : tested (sevenBlock w) delay ≤ 4 := by
  cases delay
  · exact (sevenShape w).2.2.2
  · have hv : (sevenBlock w).valid := (inputs_sound _ (array_mem w)).1
    have hs : (Seven.Path.selected (sevenBlock w)).valid := by
      unfold Seven.Path.selected
      split
      · exact hv.2.2.1
      · exact hv.2.2.2.1
    have x := (sevenShape w).2.1
    have y := hs.1
    change (Seven.Path.selected (sevenBlock w)).first ≤ 4
    omega

def search (b : Block) (delay : Bool) : ℕ :=
  (!b.known).toNat + (if delay then 0 else (!(Seven.Path.selected b).known).toNat)

theorem search_sum (a : Marks) (delay : Bool) :
    (∑ w ∈ region a, (search (sevenBlock w) delay : ℝ)) =
      (region a).card * (expose a.index + if delay then 0 else 1-known a.index) := by
  have ex : ((!a.directed).toNat : ℝ) = expose a.index := by
    rcases a with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> norm_num [expose,Marks.index]
  have eq (w : Ranks 7) (hw : w ∈ region a) :
      (search (sevenBlock w) delay : ℝ) = expose a.index +
        (if delay then 0 else 1 - (hasOrder (sevenBlock w) : ℝ)) := by
    have m := (mem_filter.mp hw).2
    rw [← ex,← m]
    unfold search hasOrder marks
    dsimp only
    cases delay <;> cases (Seven.Path.selected (sevenBlock w)).known <;> norm_num
  rw [sum_congr rfl eq]
  cases delay <;> simp [sum_add_distrib,sum_sub_distrib,known_sum,mul_add,mul_sub]

private theorem seven_slots (r : ℕ) (hr : r ≤ 4) :
    (∑ x ∈ range 7, (if r < x then 1 + (if 5 < x then 1 else 0) else 0 : ℕ)) + r = 7 := by
  have h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl <;> norm_num [sum_range_succ]

theorem low_path (w : Ranks 7) (delay : Bool) :
    (∑ x : Fin 7, (comparisons (sevenBlock w) delay x.val : ℝ)) =
      7 * ((search (sevenBlock w) delay : ℝ) + 2) - tested (sevenBlock w) delay := by
  have h := seven_slots _ (test_le w delay)
  have e :
      (∑ x : Fin 7, comparisons (sevenBlock w) delay x.val) + tested (sevenBlock w) delay =
        7 * (search (sevenBlock w) delay + 2) := by
    rw [Fin.sum_univ_eq_sum_range]
    simp only [comparisons,(sevenShape w).2.1,sum_add_distrib,sum_const,card_range,
      smul_eq_mul,search]
    omega
  rw [← Nat.cast_sum,eq_sub_iff_add_eq]
  exact_mod_cast e

theorem high_path (w : Ranks 7) (delay : Bool) :
    (comparisons (sevenBlock w) delay 7 : ℝ) = (search (sevenBlock w) delay : ℝ) + 3 := by
  have ht : tested (sevenBlock w) delay < 7 := (test_le w delay).trans_lt (by decide)
  simp only [comparisons,search,ite_eq_left ht,(sevenShape w).2.1,
    ite_eq_left (by decide : 5 < 7)]
  push_cast
  ring

/-- Exact high-visit price in each physical mark class, including both
possible positions of the known triple in the mixed undirected class. -/
theorem high_price (a : Marks) (delay : Bool) :
    (∑ w ∈ region a, (comparisons (sevenBlock w) delay 7 : ℝ)) =
      (region a).card * high (expose a.index) (known a.index) delay := by
  simp only [high_path,sum_add_distrib,search_sum,sum_const,nsmul_eq_mul,high]
  ring

/-- Exact low-visit price, summed over all seven low insertion ranks. -/
theorem low_price (a : Marks) (delay : Bool) :
    (∑ w ∈ region a, ∑ x : Fin 7, (comparisons (sevenBlock w) delay x.val : ℝ)) =
      7 * (region a).card * low (expose a.index) (known a.index) delay := by
  simp only [low_path,sum_sub_distrib,← mul_sum,sum_add_distrib,search_sum,test_sum,
    sum_const,nsmul_eq_mul,low]
  cases delay <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> ring

/-! ## The second selection on the branch below the held maximum -/

/-- The first argument of the comparisons against old keys is the
insertion slot. Thus strict comparison gives the correct answer even
when the slot number coincides with an old rank. -/
def refill (b : Block) (x : ℕ) : Block :=
  descend x (Seven.Path.selected b) (sibling b)

theorem refill_directed (w : Ranks 7) (x : ℕ) :
    (refill (sevenBlock w) x).known = decide (5 < x) := by
  have h := (sevenShape w).2.2.2
  have he := (sevenShape w).2.1
  unfold leaf at h
  unfold refill descend
  dsimp only at h ⊢
  generalize Seven.Path.selected (sevenBlock w) = t at h he ⊢
  split_ifs at h ⊢ <;> first | (rw [decide_eq_true (by omega)]) |
    (rw [decide_eq_false (by omega)])

private theorem order_after (t u : Triple) (x : ℕ) (hu : u.known = false)
    (hr : u.root ≤ t.root) :
    hasOrder (descend x t u) =
      if max (if t.known || decide (t.first > t.other) then t.first else t.other) u.root < x
      then 1 else 0 := by
  unfold descend
  dsimp only
  split <;> split
  all_goals split
  all_goals
    simp [hasOrder,Seven.Path.selected,winner,max_lt_iff]
    first | omega | split_ifs <;> first | rfl | omega | (rw [hu]; rfl)

theorem refill_order (w : Ranks 7) (x : ℕ)
    (hu : (sibling (sevenBlock w)).known = false) :
    hasOrder (refill (sevenBlock w) x) =
      if threshold (sevenBlock w) < x then 1 else 0 := by
  apply order_after _ _ _ hu
  rw [(sevenShape w).2.1]
  have v : (sevenBlock w).valid := (inputs_sound _ (array_mem w)).1
  have h1 := v.1
  have h2 := v.2.1
  have e := (sevenShape w).1
  unfold sibling
  split <;> omega

def uuu : Marks := ⟨false,false,false⟩

private theorem threshold_bound (w : Ranks 7) : threshold (sevenBlock w) ≤ 5 := by
  have v : (sevenBlock w).valid := (inputs_sound _ (array_mem w)).1
  have h1 := v.1
  have h2 := v.2.1
  have e := (sevenShape w).1
  have h := (sevenShape w).2.2.2
  unfold threshold sibling
  split <;> omega

private theorem hits (r : ℕ) (hr : r ≤ 5) :
    (∑ x : Fin 7, (if r < x.val then 1 else 0 : ℝ)) = 6 - (r : ℝ) := by
  have e : (univ.filter fun x : Fin 7 => r < x.val) = Ioi (⟨r,by omega⟩ : Fin 7) := by
    ext x
    simp [Fin.lt_def]
  rw [sum_boole,e,Fin.card_Ioi]
  change ((6 - r : ℕ) : ℝ) = _
  rw [Nat.cast_sub (by omega : r ≤ 6)]
  norm_num

theorem refill_order_sum (w : Ranks 7) (hw : w ∈ region uuu) :
    (∑ x : Fin 7, (hasOrder (refill (sevenBlock w) x.val) : ℝ)) =
      6 - (threshold (sevenBlock w) : ℝ) := by
  have h := (mem_filter.mp hw).2
  have f : (sevenBlock w).first.known = false := congrArg Marks.fst h
  have g : (sevenBlock w).other.known = false := congrArg Marks.snd h
  have u : (sibling (sevenBlock w)).known = false := by unfold sibling; split <;> assumption
  simp only [refill_order w _ u,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  exact hits _ (threshold_bound w)

/-- Averaging over the two next choices, the untouched Uuu contributes
one direction exposure and zero known-leaf hits. The touched side uses
the actual winning triple after the first descent. -/
theorem below_known :
    (∑ w ∈ region uuu, ∑ x : Fin 7,
      (hasOrder (refill (sevenBlock w) x.val) : ℝ) / 2) =
      7 * (region uuu).card * belowKnown := by
  have h := sum_congr (s₁ := region uuu) rfl (fun w hw => refill_order_sum w hw)
  rw [sum_sub_distrib,threshold_sum,sum_const,nsmul_eq_mul] at h
  simp only [div_eq_mul_inv,← sum_mul,h,belowKnown]
  ring

theorem below_exposure :
    (∑ w ∈ region uuu, ∑ x : Fin 7,
      (((!(refill (sevenBlock w) x.val).known).toNat : ℝ) + 1) / 2) =
      7 * (region uuu).card * belowExposure := by
  have h (w : Ranks 7) :
      (∑ x : Fin 7, (((!(refill (sevenBlock w) x.val).known).toNat : ℝ) + 1) / 2) =
        13 / 2 := by
    simp only [refill_directed]
    rw [Fin.sum_univ_eq_sum_range (fun x =>
      (((!decide (5 < x)).toNat : ℝ) + 1) / 2) 7]
    norm_num [sum_range_succ]
  simp only [h,sum_const,nsmul_eq_mul,belowExposure]
  ring

end
end HeapBounds.Inventory.Lower.ThirtyOne.SevenPrices

#print axioms HeapBounds.Inventory.Lower.ThirtyOne.SevenPrices.ordinary_comparisons
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.SevenPrices.known_sum
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.SevenPrices.high_price
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.SevenPrices.low_price
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.SevenPrices.below_known
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.SevenPrices.below_exposure
