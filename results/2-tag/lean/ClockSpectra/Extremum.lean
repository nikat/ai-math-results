import ClockSpectra.Classification
import ClockSpectra.Interleaving

/-!
# Existence of the erasing-table length extremum

There are finitely many capped tables and only sixteen candidate masks.
Each pair contributes at most one optimal length. We maximize those
lengths without requiring a decision procedure for realizability or
an a priori bound on the length of an optimal program.
-/

namespace ClockSpectra.Cost

def Capped (L : Nat) (P : Table (Fin 3)) :=
  P 2 = [] ∧ ∀ i, (P i).length ≤ L

def Attained (L k : Nat) :=
  ∃ (P : Table (Fin 3)) (m : Mask), Capped L P ∧ Minimum (ProgramLength P m) k

def words : Nat → List (List (Fin 3))
  | 0 => [[]]
  | L+1 => [] :: [0,1,2].flatMap (fun i => (words L).map (List.cons i))

theorem in_words {L : Nat} {w : List (Fin 3)} (h : w.length ≤ L) :
    w ∈ words L := by
  induction L generalizing w with
  | zero => simp [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h), words]
  | succ L ih =>
    rw [words, List.mem_cons]
    cases w with
    | nil => exact Or.inl rfl
    | cons i w =>
      have hi : i ∈ ([0,1,2] : List (Fin 3)) :=
        (by decide : ∀ i : Fin 3, i ∈ ([0,1,2] : List (Fin 3))) i
      exact Or.inr (List.mem_flatMap.mpr ⟨i,hi,
        List.mem_map.mpr ⟨w,ih (Nat.le_of_succ_le_succ h),rfl⟩⟩)

def pair (u v : List (Fin 3)) : Table (Fin 3)
  | 0 => u
  | 1 => v
  | 2 => []

private def casesAt (L : Nat) : List (Table (Fin 3) × Mask) :=
  (words L).flatMap fun u =>
    (words L).flatMap fun v => allMasks.map fun m => (pair u v,m)

private theorem in_casesAt {L : Nat} {P : Table (Fin 3)} {m : Mask}
    (h : Capped L P) (hm : spectrum P m) : (P,m) ∈ casesAt L := by
  have he : pair (P 0) (P 1) = P := by
    funext i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rfl
    · rfl
    · exact h.1.symm
  have im := (union_sixteen.2.2 m).mpr ⟨P,hm⟩
  refine List.mem_flatMap.mpr ⟨P 0, in_words (h.2 0), ?_⟩
  refine List.mem_flatMap.mpr ⟨P 1, in_words (h.2 1), ?_⟩
  exact List.mem_map.mpr ⟨m,im,by rw [he]⟩

/-- A finite list of partial, single-valued costs admits an attained
upper bound whenever zero is an admissible baseline. -/
private theorem maximize {α : Type} {S : Nat → Prop} (xs : List α)
    (cost : α → Nat → Prop) (base : S 0)
    (admissible : ∀ x k, cost x k → S k)
    (unique : ∀ x j k, cost x j → cost x k → j = k) :
    ∃ k, S k ∧ ∀ x ∈ xs, ∀ j, cost x j → j ≤ k := by
  induction xs with
  | nil => exact ⟨0,base,by simp⟩
  | cons x xs ih =>
    obtain ⟨k,hk,hbound⟩ := ih
    by_cases larger : ∃ j, cost x j ∧ k < j
    · obtain ⟨j,hj,hlt⟩ := larger
      refine ⟨j,admissible x j hj,?_⟩
      rw [List.forall_mem_cons]
      refine ⟨fun i hi => Nat.le_of_eq (unique x i j hi hj),?_⟩
      exact fun y hy i hi => Nat.le_trans (hbound y hy i hi) (Nat.le_of_lt hlt)
    · refine ⟨k,hk,?_⟩
      rw [List.forall_mem_cons]
      exact ⟨fun i hi => Nat.le_of_not_gt (fun h => larger ⟨i,hi,h⟩),hbound⟩

theorem exists_max (L : Nat) :
    ∃ k, Attained L k ∧ ∀ j, Attained L j → j ≤ k := by
  let cost (x : Table (Fin 3) × Mask) (k : Nat) :=
    Capped L x.1 ∧ Minimum (ProgramLength x.1 x.2) k
  have base : Attained L 0 :=
    ⟨fun _ => [],zero,⟨rfl,fun _ => Nat.zero_le _⟩,⟨[],rfl,realizes_nil _⟩,
      fun _ _ => Nat.zero_le _⟩
  have admissible (x) (k) (h : cost x k) : Attained L k := ⟨x.1,x.2,h⟩
  have unique (x) (j k) (hj : cost x j) (hk : cost x k) : j = k :=
    Nat.le_antisymm (hj.2.2 k hk.2.1) (hk.2.2 j hj.2.1)
  obtain ⟨k,hk,hbound⟩ := maximize (casesAt L) cost base admissible unique
  refine ⟨k,hk,?_⟩
  rintro j ⟨P,m,hP,hj⟩
  have hm := (spectrum_iff_length P m).mpr ⟨j,hj.1⟩
  exact hbound (P,m) (in_casesAt hP hm) j ⟨hP,hj⟩

noncomputable def worst (L : Nat) : Nat := Classical.choose (exists_max L)

theorem worst_spec (L : Nat) :
    Attained L (worst L) ∧ ∀ j, Attained L j → j ≤ worst L :=
  Classical.choose_spec (exists_max L)

end ClockSpectra.Cost
