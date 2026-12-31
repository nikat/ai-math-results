import HeapBounds.PackPrice

/-! Explicit all-size bounds with a smaller error from the unfinished path. -/

namespace HeapBounds
open Filter Repack

/-- Number of binary digits, taking one digit even for zero. -/
def digits (h : ℕ) := h.log2 + 1

def pathBound (h : ℕ) := min ((h+1)*(h+2)) (4+h*(digits h + digits (digits h) + 4))

theorem packPrice (p h : ℕ) :
    (perGroup p h : ℝ) / count p =
    4 + h * ((p:ℝ) + 1 + (2 * (h+p+1:ℝ) + p * (2 * ((h:ℝ)+1))) / (2^p+p)) := by
  have u : (0:ℝ) < 2^p + p := by positivity
  unfold perGroup sortFee reserve restFee fee count
  push_cast
  field_simp
  ring

/-- The offset is chosen so that the spill and final reassembly cost at
most two comparisons per cut per replica, in addition to sorting. -/
theorem packBudget {h d e : ℕ} (a : h < 2^d) (b : d < 2^e) (le : e ≤ d) :
    perGroup (d+e+1) h ≤ (4+h*(d+e+4))*count (d+e+1) := by
  let p := d+e+1
  have j : (h+1)*(p+1) ≤ 2^p := by
    have t : p+1 ≤ 2^e*2 := by unfold p; omega
    exact (Nat.mul_le_mul a t).trans_eq (by rw [← mul_assoc,← pow_add,← pow_succ])
  have r : restFee p h ≤ 2 * count p := by
    unfold restFee count fee
    have z := Nat.mul_le_mul_left 2 j
    linarith only [z]
  change perGroup p h ≤ (4+h*(d+e+4))*count p
  unfold perGroup sortFee reserve
  have z := Nat.mul_le_mul_left h r
  rw [show d+e+4 = p+3 by rfl]
  linarith only [z]

theorem optCost_packed {n h : ℕ} (upper : n+1 < 2^(h+1)) (p : ℕ) :
    sInf {c : ℝ | Achievable c} * (n+1) ≤ optCost n +
      4 + h * ((p:ℝ) + 1 + (2 * (h+p+1:ℝ) + p * (2 * ((h:ℝ)+1))) / (2^p+p)) := by
  obtain ⟨g,⟨j,t,c,ft,len,hg⟩,cost,_⟩ := optCost_min n
  have sm := c.size.2.1
  rw [len] at sm
  have jh := Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (sm.trans_lt upper))
  have v := batch_lower c ft len hg p
  rw [cost,packPrice] at v
  rw [add_assoc]
  apply v.trans
  gcongr

/-- For any n, the loss in the finite version of the lower bound can be
taken at most 4 + h times the sum of the digit lengths of h and of its
digit length, plus four comparisons per level. -/
theorem optCost_path_lower {n h : ℕ} (upper : n+1 < 2^(h+1)) :
    sInf {c : ℝ | Achievable c} * (n+1) ≤ optCost n + pathBound h := by
  let d := digits h
  let e := digits d
  let p := d+e+1
  have dp : d ≠ 0 := Nat.succ_ne_zero _
  have de : e ≤ d := (Nat.log2_lt dp).mpr Nat.lt_two_pow_self
  have b := packBudget (h:=h) (d:=d) (e:=e) Nat.lt_log2_self Nat.lt_log2_self de
  have pp : 0 < (count p : ℝ) := by unfold count; positivity
  have lim : (perGroup p h : ℝ) / count p ≤ 4+h*((d:ℝ)+e+4) := by
    apply (div_le_iff₀ pp).mpr
    exact_mod_cast b
  rw [packPrice] at lim
  have x := optCost_packed upper p
  unfold pathBound
  rw [Nat.cast_min,← sub_le_iff_le_add']
  apply le_min <;> rw [sub_le_iff_le_add']
  · push_cast
    exact optCost_finite_lower upper
  · push_cast
    rw [add_assoc] at x
    exact x.trans (add_le_add_right lim _)

def PathTest (b : ℝ) (n : ℕ) : Prop :=
  ∃ (h : ℕ) (p : Prog), 2^h ≤ n+1 ∧ n+1 < 2^(h+1) ∧ AdmissibleAt n p ∧
    mean n p + pathBound h < b*(n+1)

theorem PathTest.sound {b : ℝ} {n : ℕ} (t : PathTest b n) :
    sInf {c : ℝ | Achievable c} < b := by
  obtain ⟨h,p,_,hi,g,lt⟩ := t
  exact lt_of_mul_lt_mul_right (lt_of_le_of_lt (optCost_path_lower hi)
    (lt_of_le_of_lt (add_le_add_left (optCost_le g) _) lt)) (by positivity)

theorem pathTest_eventually {b : ℝ} (hb : sInf {c : ℝ | Achievable c} < b) :
    ∀ᶠ n : ℕ in atTop, PathTest b n := by
  filter_upwards [finiteTest_eventually hb] with n hn
  obtain ⟨h,p,a,b,g,e⟩ := hn
  refine ⟨h,p,a,b,g,lt_of_le_of_lt (add_le_add_right ?_ _) e⟩
  unfold pathBound
  push_cast
  exact min_le_left _ _

theorem pathTest_iff (b : ℝ) :
    sInf {c : ℝ | Achievable c} < b ↔ ∃ n, PathTest b n :=
  ⟨fun h => (pathTest_eventually h).exists,fun ⟨_,t⟩ => t.sound⟩

end HeapBounds
