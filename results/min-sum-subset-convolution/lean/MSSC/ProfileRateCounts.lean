import MSSC.ProfileRateStability

import MSSC.PackZeroScore

/-! Finite multiplicities are exactly the counts of the quota enumerator. -/
namespace MSSC.Edition2.Profile
noncomputable section
open Mass
variable {D : Design}

open MSSC.Covering.Quota

theorem ways_eq_choose (n k : ℕ) : ways n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => rw [ways_succ,Nat.choose_succ_succ,ih,ih,add_comm]

def subsets (a b : ℕ) := ways (a+b) a
def triples (a b c : ℕ) := Binary.Site.mass a b c

theorem subsets_pos (a b : ℕ) : 0 < subsets a b :=
  (ways_pos _ _).mpr (Nat.le_add_right _ _)

theorem triples_pos (a b c : ℕ) : 0 < triples a b c :=
  Binary.Site.mass_pos a b c

theorem subsets_eq (a b : ℕ) : subsets a b = (a+b).choose a := ways_eq_choose _ _

theorem subsets_symm (a b : ℕ) : subsets a b = subsets b a := by
  rw [subsets_eq,subsets_eq,add_comm b a,← Nat.choose_symm (Nat.le_add_right a b)]
  simp

theorem subsets_zero (a : ℕ) : subsets a 0 = 1 := by
  rw [subsets_symm]; exact ways_nil _

theorem triples_zero (a b : ℕ) : triples a b 0 = subsets a b := by
  simp only [triples, Binary.Site.mass,add_zero,ways_nil,mul_one,subsets]

theorem lg_product {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    lg ↑(a*b) = lg a + lg b := by
  rw [Nat.cast_mul,lg_mul (by positivity) (by positivity)]

theorem lg_power (a b : ℕ) : lg ↑(a^b) = b * lg a := by
  simp only [Nat.cast_pow,lg,Real.log_pow,mul_div_assoc]

theorem subsets_gap {a b m : ℕ} (h : a+b ≤ m) :
    |lg (subsets a b) - H a b 0| ≤ 2*bill m := by
  rw [subsets_eq]
  exact log_binomial h

theorem triples_gap {a b c m : ℕ} (h : a+b+c ≤ m) :
    |lg (triples a b c) - H a b c| ≤ 4*bill m := by
  have t : triples a b c = subsets (b+c) a * subsets b c := by
    rw [subsets_symm (b+c),subsets_symm b,triples,Binary.Site.mass,subsets,subsets,
      add_assoc,add_comm c b]
  have e : H (a:ℝ) b c = H ((b:ℝ)+c) a 0 + H b c 0 := by
    rw [← H_XY (by positivity) (by positivity) (by positivity),
      H_expanded (by positivity) (by positivity) (by positivity),
      H_expanded (a:=(b:ℝ)) (by positivity) (by positivity) (by positivity),
      show (b:ℝ)+c+a=a+b+c by ring]
    ring
  rw [t,lg_product (subsets_pos _ _) (subsets_pos _ _),e,add_sub_add_comm,← Nat.cast_add]
  have r := add_le_add (subsets_gap (show b+c+a ≤ m by omega)) (subsets_gap (show b+c ≤ m by omega))
  rw [← add_mul,show (2:ℝ)+2=4 by norm_num] at r
  exact (abs_add_le _ _).trans r

theorem lg_floor {m : ℕ} (hm : 0 < m) :
    (m.log2:ℝ) ≤ lg m ∧ lg m < (m.log2:ℝ)+1 := by
  have h₁ : (2:ℝ)^m.log2 ≤ m := by exact_mod_cast Nat.log2_self_le hm.ne'
  have h₂ : (m:ℝ) < (2:ℝ)^(m.log2+1) := by exact_mod_cast (Nat.lt_log2_self : m < 2^(m.log2+1))
  have a := lg_mono (by positivity) h₁
  have b := div_lt_div_of_pos_right (Real.log_lt_log (by positivity) h₂) logTwo
  change lg m < lg ((2:ℝ)^(m.log2+1)) at b
  rw [lg_pow] at a
  rw [lg_pow,Nat.cast_add,Nat.cast_one] at b
  exact ⟨a,b⟩

theorem near_triples {x y z : Sample D → ℕ} (h : ∀ s, x s + y s + z s ≤ s.n) :
    Near (fun s => lg (triples (x s) (y s) (z s))) (fun s => H (x s) (y s) (z s)) :=
  ⟨4,by norm_num,fun s => (triples_gap (h s)).trans
    (mul_le_mul_of_nonneg_left s.bill_le (by norm_num))⟩

theorem near_subsets {x y : Sample D → ℕ} (h : ∀ s, x s + y s ≤ s.n) :
    Near (fun s => lg (subsets (x s) (y s))) (fun s => H (x s) (y s) 0) :=
  ⟨2,by norm_num,fun s => (subsets_gap (h s)).trans
    (mul_le_mul_of_nonneg_left s.bill_le (by norm_num))⟩

theorem repeated_gap {a b c : ℕ} (h : a+b+c ≤ scale) (s : Sample D) :
    |s.b*lg (triples (s.N*a) (s.N*b) (s.N*c)) - s.q.l*(Formula.ent a b c).val| ≤
      4*s.error := by
  have t : s.N*a+s.N*b+s.N*c ≤ s.L := by
    unfold Sample.L
    rw [← mul_add,← mul_add]
    exact Nat.mul_le_mul_left _ h
  have e := triples_gap t
  simp only [Nat.cast_mul,H_scale] at e
  rw [s.ql,mul_assoc,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),Formula.val_ent]
  refine (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left s.second (by norm_num)

theorem near_repeated {a b c : ℕ} (h : a+b+c ≤ scale) :
    Near (D:=D) (fun s => s.b*lg (triples (s.N*a) (s.N*b) (s.N*c)))
      (fun s => s.p.l*(Formula.ent a b c).val) :=
  Near.trans ⟨4,by norm_num,repeated_gap h⟩ (Sample.nearl.mul _)

end
end MSSC.Edition2.Profile
