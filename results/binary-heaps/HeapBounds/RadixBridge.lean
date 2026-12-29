import HeapBounds.RadixClose
import HeapBounds.Mass

/-!
# Reconciling the last length cutoff

The same nine-letter transition suffices for every layer. The cutoff
at length eight is constant on each word class and can be applied
after collecting the two directions. The unit threshold was already
applied to each direction individually.
-/
namespace HeapBounds.Truncation.Routing.Fast
open Fast.Tree Sparse

def short (e : Word × ℕ) : Bool := decide (e.1.length ≤ 8)

theorem shorter (a : Sparse.Rows State) :
    Sparse.keep (a.map (closeN 8)) = (Sparse.keep (a.map (closeN 9))).filter short := by
  induction a with
  | nil => rfl
  | cons e t ih =>
    rcases e with ⟨⟨d,w⟩,x⟩
    by_cases h : w.length ≤ 8
    · have j : w.length ≤ 9 := by omega
      simp [Sparse.keep,closeN,short,h,j,List.filter_cons] at ih ⊢
      split <;> simp [short,h,ih]
    · by_cases j : w.length ≤ 9 <;>
        simp [Sparse.keep,closeN,short,h,j,List.filter_filter] at ih ⊢ <;>
        simpa [h] using ih

theorem before_pack (m : ℕ) (a : Sparse.Rows Word) :
    a.flatMap (oneN m 8) = (a.flatMap (oneN m 9)).filter short := by
  induction a with
  | nil => rfl
  | cons e t ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.filter_append,ih]
    exact congrArg (· ++ _) (shorter _)

theorem filter_hist (i : Word) (t : Sparse.Rows Word) :
    hist i (t.filter short) = if i.length ≤ 8 then hist i t else 0 := by
  induction t with
  | nil => simp
  | cons e t ih =>
    simp only [hist,List.filter_cons,List.map_cons,List.sum_cons] at ih ⊢
    by_cases h : e.1 = i
    · by_cases a : i.length ≤ 8 <;> simp [short,h,a] at ih ⊢ <;> exact ih
    · by_cases a : e.1.length ≤ 8 <;> simp [short,h,a] <;> exact ih

theorem filter_packed (t : Sparse.Rows Word) :
    (packed (t.filter short)).Perm ((packed t).filter short) := by
  apply (List.perm_ext_iff_of_nodup (nodup_packed _) ((nodup_packed t).filter _)).mpr
  rintro ⟨p,x⟩
  simp only [List.mem_filter,mem_packed,filter_hist,short,decide_eq_true_eq]
  by_cases a : p.length ≤ 8
  · simp [a]
  · by_cases h : x = 0 <;> simp [a,h,eq_comm]

def sweep (k : ℕ) : ℕ → Tree → Tree
  | 0, t => t
  | r+1, t => sweep k r (layer (2^(k+r+1)-1) 9 [] t)

theorem descend_perm (k r : ℕ) {a : Sparse.Rows Word} {t : Tree}
    (ha : a.Perm (view t)) :
    (descendN k (r+1) a).Perm ((view (sweep k (r+1) t)).filter short) := by
  induction r generalizing a t with
  | zero =>
    rw [descendN,descendN,sweep,sweep]
    simp only [ite_true,Nat.add_zero]
    rw [before_pack]
    exact (filter_packed _).trans ((layer_perm ha (2^(k+1)-1) 9).filter short)
  | succ r ih =>
    rw [descendN,sweep]
    simp only [Nat.succ_ne_zero,ite_false]
    exact ih (layer_perm ha _ _)

end HeapBounds.Truncation.Routing.Fast
