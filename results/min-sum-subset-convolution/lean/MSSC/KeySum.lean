import MSSC.TallyBatch
import MSSC.TallyCore

/-! At one mask address, counting all structural keys recovers the
passing moving occurrences among the cuts of the split. -/
namespace MSSC.Covering.Tier.Plan
open Join

variable {n : Nat} (s : Plan n) (u : Mask.Addr s.D.bits) (Q : Nat) (X Y Z : Table n)

def hits (i : Nat) := groupCount s.D u Q X Y Z s.ts s.js i

theorem hits_outside {i : Nat} (hi : 2^n ≤ i) : s.hits u Q X Y Z i = 0 := by
  have empty : leftGroup s.D u s.ts i = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x _ h
    have eq : leftKey s.D u x.1 x.2 = i := of_decide_eq_true h
    have := leftKey_lt s.D u x.1 x.2
    omega
  rw [hits,groupCount,empty]
  rfl

theorem hits_le_pow (i : Nat) : s.hits u Q X Y Z i ≤ 2^n := by
  by_cases lt : i < 2^n
  · exact Nat.le_trans (groupCount_bound s.D u Q X Y Z s.ht s.hj ⟨i,lt⟩)
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
  · rw [hits_outside s u Q X Y Z (Nat.le_of_not_lt lt)]
    exact Nat.zero_le _

theorem hits_le (i : Nat) : s.hits u Q X Y Z i ≤ (2^n)*(2^n) :=
  Nat.le_trans (s.hits_le_pow u Q X Y Z i) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos n))

/-- Every partial sum fits in the same bound as the full key loop. -/
theorem hits_prefix_le {r : Nat} (hr : r ≤ 2^n) :
    ((List.range r).map (s.hits u Q X Y Z)).sum ≤ (2^n)*(2^n) := by
  suffices h : ∀ k, ((List.range k).map (s.hits u Q X Y Z)).sum ≤ k * 2^n from
    Nat.le_trans (h r) (Nat.mul_le_mul_right _ hr)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,
      List.sum_singleton,Nat.succ_mul]
    exact Nat.add_le_add ih (s.hits_le_pow u Q X Y Z k)

theorem hits_sum_le :
    ((List.range (2^n)).map (s.hits u Q X Y Z)).sum ≤ (2^n)*(2^n) :=
  s.hits_prefix_le u Q X Y Z (Nat.le_refl _)

theorem hits_sum_full :
    ((List.range (2^n)).map (s.hits u Q X Y Z)).sum = fullHits s.D u Q X Y Z s.ts s.js :=
  groupCount_sum s.D u Q X Y Z s.ts s.js List.nodup_range (cover_range s.D u s.ts s.js)

theorem hits_sum_labels :
    ((List.range (2^n)).map (s.hits u Q X Y Z)).sum =
      (validLabels s.ts s.js).countP (retain s.D u Q X Y Z) :=
  (s.hits_sum_full u Q X Y Z).trans ((labels s.D u s.ht s.hj).count Q X Y Z)

theorem hits_sum :
    ((List.range (2^n)).map (s.hits u Q X Y Z)).sum =
      (recipients s.r s.cuts).countP (retain s.D u Q X Y Z) :=
  (s.hits_sum_labels u Q X Y Z).trans (s.exact_pairs.countP_eq _).symm

theorem hits_sum_cuts :
    ((List.range (2^n)).map (s.hits u Q X Y Z)).sum =
      s.cuts.countP (fun x => retain s.D u Q X Y Z (recipient s.r x)) := by
  rw [hits_sum,recipients,List.countP_map]
  rfl

theorem hits_sum_reports :
    ((addresses s.D.bits).map fun a =>
      ((List.range (2^n)).map (s.hits a Q X Y Z)).sum).sum =
      s.D.reports s.r s.cuts (fun x y z => ExactFilter.hit Q (X x+Y y-Z z)) :=
  (split_reports s.r s.D Q X Y Z s.hp s.len).symm

end MSSC.Covering.Tier.Plan
