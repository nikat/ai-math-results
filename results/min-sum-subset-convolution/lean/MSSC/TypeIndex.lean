import MSSC.SplitMass

/-!
One representative per ternary histogram. The outer range selects the
number of positions of colour 0 or 1. The inner range selects how many
of these are of colour 0. This triangular index visits every type once.
-/
namespace MSSC.Covering

private def sortedWord (x y z : Nat) : List Tint :=
  List.replicate x 0 ++ List.replicate y 1 ++ List.replicate z 2

private theorem sorted_zero (x y z : Nat) : (sortedWord x y z).count 0 = x := by
  simp [sortedWord, List.count_replicate]

private theorem sorted_one (x y z : Nat) : (sortedWord x y z).count 1 = y := by
  simp [sortedWord, List.count_replicate]

private theorem sorted_two (x y z : Nat) : (sortedWord x y z).count 2 = z := by
  simp [sortedWord, List.count_replicate]

def canonical (w : List Tint) : List Tint :=
  sortedWord (w.count 0) (w.count 1) (w.count 2)

theorem canonical_perm (w : List Tint) : w.Perm (canonical w) := by
  apply List.perm_iff_count.mpr
  intro c
  change Fin 3 at c
  have cases : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases cases with rfl|rfl|rfl <;> simp [canonical, sorted_zero, sorted_one, sorted_two]

theorem canonical_eq_iff {u v : List Tint} : canonical u = canonical v ↔ u.Perm v := by
  constructor
  · intro eq
    have p := canonical_perm u
    rw [eq] at p
    exact p.trans (canonical_perm v).symm
  · intro p
    simp only [canonical, p.count_eq]

theorem canonical_idem (w : List Tint) : canonical (canonical w) = canonical w :=
  canonical_eq_iff.mpr (canonical_perm w).symm

private def histogramRow (n i : Nat) : List (List Tint) :=
  (List.range (i+1)).map fun x => sortedWord x (i-x) (n-i)

def histograms (n : Nat) : List (List Tint) :=
  (List.range (n+1)).flatMap (histogramRow n)

theorem canonical_mem (w : List Tint) : canonical w ∈ histograms w.length := by
  have counts := count_total w
  refine List.mem_flatMap.mpr ⟨w.count 0 + w.count 1,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_map.mpr ⟨w.count 0,List.mem_range.mpr (by omega),?_⟩
  unfold canonical
  rw [show w.count 0 + w.count 1 - w.count 0 = w.count 1 by omega,
    show w.length - (w.count 0 + w.count 1) = w.count 2 by omega]

theorem histogram_size {n : Nat} {q : List Tint} (h : q ∈ histograms n) : q.length = n := by
  obtain ⟨i,hi,hq⟩ := List.mem_flatMap.mp h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
  have u := List.mem_range.mp hi
  have v := List.mem_range.mp hx
  simp [sortedWord]
  omega

theorem histogram_canonical {n : Nat} {q : List Tint} (h : q ∈ histograms n) :
    canonical q = q := by
  obtain ⟨i,_,hq⟩ := List.mem_flatMap.mp h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hq
  rw [canonical, sorted_zero, sorted_one, sorted_two]

theorem mem_histograms {n : Nat} {q : List Tint} :
    q ∈ histograms n ↔ q.length = n ∧ canonical q = q := by
  constructor
  · intro h; exact ⟨histogram_size h,histogram_canonical h⟩
  · rintro ⟨len,eq⟩
    have h := canonical_mem q
    rwa [eq,len] at h

theorem histogram_unique {n : Nat} {w q : List Tint} (h : q ∈ histograms n)
    (p : w.Perm q) : canonical w = q :=
  (canonical_eq_iff.mpr p).trans (histogram_canonical h)

private theorem row_nodup (n i : Nat) : (histogramRow n i).Nodup := by
  apply List.nodup_range.map
  intro x y ne eq
  have p := congrArg (fun q : List Tint => q.count 0) eq
  simp only [sorted_zero] at p
  exact ne p

private theorem row_index {n i : Nat} {q : List Tint} (h : q ∈ histogramRow n i) :
    q.count 0 + q.count 1 = i := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  rw [sorted_zero,sorted_one]
  have := List.mem_range.mp hx
  omega

private theorem rows_nodup (n : Nat) (is' : List Nat) (h : is'.Nodup) :
    (is'.flatMap (histogramRow n)).Nodup := by
  induction is' with
  | nil => exact List.nodup_nil
  | cons i tail ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨row_nodup n i, ih ht, ?_⟩
    intro a ha b hb eq
    subst b
    obtain ⟨j,hj,hb⟩ := List.mem_flatMap.mp hb
    have same := (row_index ha).symm.trans (row_index hb)
    exact hi (same.symm ▸ hj)

theorem histograms_nodup (n : Nat) : (histograms n).Nodup :=
  rows_nodup n _ List.nodup_range

private theorem triangle (n k : Nat) :
    ((List.range k).flatMap (histogramRow n)).length * 2 = k * (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, Nat.add_mul, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, histogramRow,
      List.length_map, List.length_range]
    rw [Nat.mul_succ (k+1) (k+1), Nat.succ_mul k (k+1)]
    omega

theorem histograms_exact (n : Nat) :
    (histograms n).length = (n+1)*(n+2)/2 :=
  (Nat.div_eq_of_eq_mul_left (by decide) (triangle n (n+1)).symm).symm

theorem histograms_length (n : Nat) : (histograms n).length ≤ (n+1)^2 := by
  have eq : (histograms n).length * 2 = (n+1)*(n+2) := triangle n (n+1)
  rw [Nat.mul_succ (n+1) (n+1)] at eq
  rw [Nat.pow_two]
  have ge := Nat.mul_le_mul_left (n+1) (show 1 ≤ n+1 by omega)
  omega

#guard histograms 0 == [[]]
#guard canonical [2,1,1,0,2,0,0] == [0,0,0,1,1,2,2]
#guard (histograms 10).length == 66

end MSSC.Covering
