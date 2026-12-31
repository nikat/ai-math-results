import MSSC.TierCapacity

/-! Select entire slices for the prefix. The indexed version retains
the position of each slice even when some slices are empty. -/
namespace MSSC.Covering.Tier.Plan
open Quota

variable {n : Nat} (s : Plan n)

theorem jp_unique {j k : Nat} (hj : j < s.jp.length) (hk : k < s.jp.length)
    {i : Fin n} (u : i ∈ s.jp[j].positions) (v : i ∈ s.jp[k].positions) : j = k := by
  have nd : (coordinates s.jp).Nodup := slices_nd (second s.r) s.hp s.len
  have disjoint := List.pairwise_iff_getElem.mp (List.pairwise_flatMap.mp nd).2
  have notLt (lt : j < k) := disjoint j k hj hk lt i u i v rfl
  have notGt (gt : k < j) := disjoint k j hk hj gt i v i u rfl
  exact Nat.le_antisymm (Nat.le_of_not_gt notGt) (Nat.le_of_not_gt notLt)

def preselectAt (pick : Part n → Nat → Bool) (i : Fin n) : Bool :=
  s.jp.zipIdx.any (fun z => pick z.1 z.2 && decide (i ∈ z.1.positions))

theorem preselectAt_eq (pick : Part n → Nat → Bool) {j : Nat} (hj : j < s.jp.length)
    {i : Fin n} (hi : i ∈ s.jp[j].positions) :
    s.preselectAt pick i = pick s.jp[j] j := by
  rw [preselectAt,Bool.eq_iff_iff,List.any_eq_true]
  constructor
  · rintro ⟨z,hz,selected⟩
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hz
    rw [List.getElem_zipIdx,Nat.zero_add] at selected
    have h : k < s.jp.length := by simpa using hk
    simp only [Bool.and_eq_true,decide_eq_true_eq] at selected
    have eq := s.jp_unique hj h hi selected.2
    subst k
    exact selected.1
  · intro selected
    have h : j < s.jp.zipIdx.length := by simpa using hj
    refine ⟨_,List.getElem_mem h,?_⟩
    simp [List.getElem_zipIdx,selected,hi]

theorem preselectAt_whole (pick : Part n → Nat → Bool) : s.Whole (s.preselectAt pick) := by
  intro p hp i hi j hj
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hp
  exact (s.preselectAt_eq pick hk hi).trans (s.preselectAt_eq pick hk hj).symm

def preselect (pick : Part n → Bool) (i : Fin n) : Bool :=
  s.jp.any (fun p => pick p && decide (i ∈ p.positions))

theorem preselect_iff (pick : Part n → Bool) (i : Fin n) :
    s.preselect pick i = true ↔ ∃ p ∈ s.jp, pick p = true ∧ i ∈ p.positions := by
  simp only [preselect,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]

theorem preselect_eq (pick : Part n → Bool) {p : Part n} (hp : p ∈ s.jp)
    {i : Fin n} (hi : i ∈ p.positions) : s.preselect pick i = pick p := by
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hp
  have select : s.preselect pick i = s.preselectAt (fun q _ => pick q) i := by
    unfold preselect
    rw [←List.zipIdx_map_fst 0 s.jp,List.any_map]
    rfl
  exact select.trans (s.preselectAt_eq _ hk hi)

theorem preselect_whole (pick : Part n → Bool) : s.Whole (s.preselect pick) :=
  fun _ hp _ hi _ hj => (s.preselect_eq pick hp hi).trans (s.preselect_eq pick hp hj).symm

/-- In each prefix/suffix pair, observe the even-indexed prefix.
An unpaired final prefix is observed as well. -/
def alternating : Fin n → Bool := s.preselectAt (fun _ j => decide (j % 2 = 0))

theorem alternating_eq {j : Nat} (hj : j < s.jp.length) {i : Fin n}
    (hi : i ∈ s.jp[j].positions) : s.alternating i = decide (j % 2 = 0) :=
  s.preselectAt_eq (fun _ j => decide (j % 2 = 0)) hj hi

theorem alternating_whole : s.Whole s.alternating := s.preselectAt_whole _

end MSSC.Covering.Tier.Plan
