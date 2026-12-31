import MSSC.CutCover

/-!
Split suffix words by the positions occupied by the two active colours.
Within each cell the support is fixed, and its active letters range over
all words with the required multiplicities.
-/
namespace MSSC.Covering

def supportWord (q : List Tint) : List Tint :=
  q.map fun i => if i = 2 then (2 : Tint) else 0

def activeWord (q : List Tint) : List Tint := q.filter (· != 2)

/-- Replace the non-2 positions of s by successive letters of a.
The default head is never used on a compatible pair of words. -/
def weave : List Tint → List Tint → List Tint
  | [], _ => []
  | i::s, a => if i = 2 then 2 :: weave s a else a.headD 0 :: weave s a.tail

def suffixCells (q : List Tint) : List Shape :=
  (typeWords (supportWord q)).map fun s => (typeWords (activeWord q)).map (weave s)

theorem supportWord_counts (q : List Tint) :
    (supportWord q).count 0 = (activeWord q).length ∧
    (supportWord q).count 1 = 0 ∧ (supportWord q).count 2 = q.count 2 := by
  induction q with
  | nil => decide
  | cons c q ih =>
    have cases := (show ∀ i : Tint, i = 0 ∨ i = 1 ∨ i = 2 by decide) c
    rcases cases with rfl|rfl|rfl <;> simp [supportWord,activeWord] at * <;> simp [ih]

theorem activeWord_counts (q : List Tint) :
    (activeWord q).count 0 = q.count 0 ∧ (activeWord q).count 1 = q.count 1 ∧
    (activeWord q).count 2 = 0 := by
  induction q with
  | nil => decide
  | cons c q ih =>
    have cases := (show ∀ i : Tint, i = 0 ∨ i = 1 ∨ i = 2 by decide) c
    rcases cases with rfl|rfl|rfl <;> simp [activeWord] at * <;> simp [ih]

theorem weave_split (w : List Tint) : weave (supportWord w) (activeWord w) = w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    by_cases hc : c = 2
    · subst c
      simpa [supportWord,activeWord,weave] using ih
    · simpa [supportWord,activeWord,weave,hc] using ih

private theorem split_weave_aux {s a : List Tint} (len : s.count 0 = a.length)
    (hs : 1 ∉ s) (ha : 2 ∉ a) :
    supportWord (weave s a) = s ∧ activeWord (weave s a) = a := by
  induction s generalizing a with
  | nil =>
    have : a = [] := List.length_eq_zero_iff.mp len.symm
    subst a; exact ⟨rfl,rfl⟩
  | cons c s ih =>
    simp only [List.mem_cons,not_or] at hs
    obtain ⟨hc,hs⟩ := hs
    have cases := (show ∀ i : Tint, 1 ≠ i → i = 0 ∨ i = 2 by decide) c hc
    rcases cases with rfl|rfl
    · cases a with
      | nil => simp at len
      | cons i a =>
        simp only [List.mem_cons,not_or] at ha
        obtain ⟨hi,ha⟩ := ha
        have tail := ih (a := a) (by simpa using len) hs ha
        simpa [supportWord,activeWord,weave,Ne.symm hi] using tail
    · have tail := ih (a := a) (by simpa using len) hs ha
      simpa [supportWord,activeWord,weave] using tail

theorem split_weave {s a q : List Tint} (hs : s.Perm (supportWord q))
    (ha : a.Perm (activeWord q)) :
    supportWord (weave s a) = s ∧ activeWord (weave s a) = a := by
  apply split_weave_aux
  · rw [hs.count_eq, ha.length_eq, (supportWord_counts q).1]
  · exact List.count_eq_zero.mp ((hs.count_eq 1).trans (supportWord_counts q).2.1)
  · exact List.count_eq_zero.mp ((ha.count_eq 2).trans (activeWord_counts q).2.2)

theorem weave_perm {s a q : List Tint} (hs : s.Perm (supportWord q))
    (ha : a.Perm (activeWord q)) : (weave s a).Perm q := by
  obtain ⟨supp,active⟩ := split_weave hs ha
  apply List.perm_iff_count.mpr
  intro i
  have cases := (show ∀ i : Tint, i = 0 ∨ i = 1 ∨ i = 2 by decide) i
  rcases cases with rfl|rfl|rfl
  · rw [← (activeWord_counts _).1, active, ha.count_eq, (activeWord_counts q).1]
  · rw [← (activeWord_counts _).2.1, active, ha.count_eq, (activeWord_counts q).2.1]
  · rw [← (supportWord_counts _).2.2, supp, hs.count_eq, (supportWord_counts q).2.2]

theorem mem_suffixCells {w q : List Tint} : w ∈ (suffixCells q).flatten ↔ w.Perm q := by
  constructor
  · intro h
    obtain ⟨c,hc,hw⟩ := List.mem_flatten.mp h
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
    exact weave_perm (mem_typeWords.mp hs) (mem_typeWords.mp ha)
  · intro h
    have hs : (supportWord w).Perm (supportWord q) := h.map _
    have ha : (activeWord w).Perm (activeWord q) := h.filter _
    exact List.mem_flatten.mpr
      ⟨_,List.mem_map.mpr ⟨_,mem_typeWords.mpr hs,rfl⟩,
        List.mem_map.mpr ⟨_,mem_typeWords.mpr ha,weave_split w⟩⟩

theorem suffixCells_length (q : List Tint) :
    (suffixCells q).length = classCount (supportWord q) := by
  rw [suffixCells,List.length_map,classCount_eq]

theorem suffixCells_width {q : List Tint} {c : Shape} (h : c ∈ suffixCells q) :
    c.length = classCount (activeWord q) := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  rw [List.length_map,classCount_eq]

theorem suffixCells_support {q : List Tint} {c : Shape} (h : c ∈ suffixCells q)
    {x y : List Tint} (hx : x ∈ c) (hy : y ∈ c) : supportWord x = supportWord y := by
  obtain ⟨_,hs,rfl⟩ := List.mem_map.mp h
  obtain ⟨_,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,hb,rfl⟩ := List.mem_map.mp hy
  have p := mem_typeWords.mp hs
  rw [(split_weave p (mem_typeWords.mp ha)).1, (split_weave p (mem_typeWords.mp hb)).1]

theorem suffix_factor (q : List Tint) :
    classCount (supportWord q) * classCount (activeWord q) = classCount q := by
  have aux : classCount (activeWord q) * mult q = mult (supportWord q) := by
    obtain ⟨s0,s1,s2⟩ := supportWord_counts q
    obtain ⟨a0,a1,a2⟩ := activeWord_counts q
    have h := classCount_mul (activeWord q)
    rw [mult,a0,a1,a2,show fact 0 = 1 from rfl,Nat.mul_one] at h
    rw [mult,mult,s0,s1,s2,show fact 0 = 1 from rfl,Nat.mul_one,
      ← Nat.mul_assoc, h]
  apply Nat.eq_of_mul_eq_mul_right (mult_pos q)
  rw [Nat.mul_assoc,aux,classCount_mul,classCount_mul,supportWord,List.length_map]

#guard suffixCells [2,1,0] ==
  [[[0,1,2],[1,0,2]],[[0,2,1],[1,2,0]],[[2,0,1],[2,1,0]]]
#guard suffixCells [] == [[[]]]

end MSSC.Covering
