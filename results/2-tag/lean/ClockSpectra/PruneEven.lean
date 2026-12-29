import ClockSpectra.PruneMass

/-!
# Exact recognition for all even productions on any finite alphabet

Without erasures every rule then has length at least two. In a bounded
orbit, any word of maximum length must reproduce that length in both
sections. The letters that occur at maximum length therefore form a
closed subsystem with all rules of length two.
-/

namespace ClockSpectra.Prune
variable {α : Type} {P : Table α} {w : List α} {n : Nat}

private theorem max_run (h : Bounded P w) :
    ∃ xs, ∀ ys, (run P w ys).length ≤ (run P w xs).length := by
  obtain ⟨B,hB⟩ := h
  induction B with
  | zero => exact ⟨[],fun ys => Nat.le_trans (hB ys) (Nat.zero_le _)⟩
  | succ b ih =>
    by_cases ha : ∃ xs, (run P w xs).length = b+1
    · obtain ⟨xs,hx⟩ := ha
      exact ⟨xs,fun ys => hx ▸ hB ys⟩
    · apply ih
      intro ys
      have hy := hB ys
      have he : (run P w ys).length ≠ b+1 := fun he => ha ⟨ys,he⟩
      omega

private theorem total_length (h : ∀ i, 2 ≤ (P i).length) (w : List α) :
    2 * w.length ≤ (sweep P false w).length + (sweep P true w).length ∧
    ((sweep P false w).length + (sweep P true w).length ≤ 2*w.length →
      ∀ i ∈ w, (P i).length = 2) := by
  induction w with
  | nil => simp [sweep]
  | cons i w ih =>
    simp only [sweep, Bool.false_eq_true,ite_false,ite_true,List.length_append,
      List.length_cons,List.mem_cons]
    have hi := h i
    obtain ⟨hl,hr⟩ := ih
    refine ⟨by omega,fun hub j hj => ?_⟩
    rcases hj with rfl|hj
    · omega
    · exact hr (by omega) j hj

private theorem coverage {i j : α} (hi : i ∈ w) (hj : j ∈ P i) :
    j ∈ sweep P false w ∨ j ∈ sweep P true w := by
  induction w with
  | nil => simp at hi
  | cons k w ih =>
    simp only [sweep,Bool.false_eq_true,ite_false,ite_true,List.mem_append]
    rcases List.mem_cons.mp hi with rfl|hi
    · exact .inl (.inl hj)
    · rcases ih hi with h|h
      · exact .inr h
      · exact .inl (.inr h)

private theorem run_one (P : Table α) (x : Bool) (w : List α) (xs : List Bool) :
    run P w (xs ++ [x]) = sweep P x (run P w xs) := by
  induction xs generalizing w with
  | nil => rfl
  | cons y ys ih => exact ih (sweep P y w)

theorem closed_core (h : ∀ i, 2 ≤ (P i).length) (hw : Bounded P w) (hn : w ≠ []) :
    ∃ S : α → Prop, (∃ i, S i) ∧
      ∀ i, S i → (P i).length = 2 ∧ ∀ j ∈ P i, S j := by
  obtain ⟨xs,hx⟩ := max_run hw
  let N := (run P w xs).length
  let occurs := fun i => ∃ ys, (run P w ys).length = N ∧ i ∈ run P w ys
  have hpos : 0 < N := Nat.lt_of_lt_of_le (List.length_pos_iff.mpr hn) (hx [])
  have hit : ∃ i, occurs i := by
    have hn' : run P w xs ≠ [] := List.length_pos_iff.mp hpos
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ hn'
    exact ⟨i,xs,rfl,hi⟩
  refine ⟨occurs,hit,?_⟩
  rintro i ⟨ys,hy,hi⟩
  have h0 := hx (ys ++ [false])
  have h1 := hx (ys ++ [true])
  rw [run_one] at h0 h1
  change _ ≤ N at h0 h1
  obtain ⟨hl,hr⟩ := total_length h (run P w ys)
  refine ⟨hr (by omega) _ hi,?_⟩
  intro j hj
  rcases coverage hi hj with h'|h'
  · exact ⟨ys ++ [false],by rw [run_one]; omega,by rw [run_one]; exact h'⟩
  · exact ⟨ys ++ [true],by rw [run_one]; omega,by rw [run_one]; exact h'⟩

private theorem core_bounded {S : α → Prop} (h : ∀ i, S i →
    (P i).length = 2 ∧ ∀ j ∈ P i, S j) {i} (hi : S i) :
    Bounded P [i] := by
  have pair (u : List α) (h2 : u.length = 2) : ∃ a b, u = [a,b] := by
    match u with
    | [] | [_] | _::_::_::_ => simp at h2
    | [a,b] => exact ⟨a,b,rfl⟩
  have stable (u : List α) (hu : u.length = 2) (hs : ∀ j ∈ u, S j)
      (xs : List Bool) : (run P u xs).length = 2 := by
    induction xs generalizing u with
    | nil => exact hu
    | cons x xs ih =>
      obtain ⟨a,b,rfl⟩ := pair _ hu
      have ha := h a (hs a (by simp))
      have hb := h b (hs b (by simp))
      cases x <;> simp only [run,sweep,Bool.false_eq_true,ite_true,ite_false,List.append_nil]
      · exact ih _ ha.1 ha.2
      · exact ih _ hb.1 hb.2
  refine ⟨2,?_⟩
  rintro (_|⟨x,xs⟩)
  · exact Nat.le_succ 1
  · cases x <;> simp [run,sweep,stable (P i) (h i hi).1 (h i hi).2]

theorem eraser_bounded {i} (hi : P i = []) : Bounded P [i] := by
  refine ⟨1,?_⟩
  rintro (_|⟨x,xs⟩)
  · exact Nat.le_refl _
  · cases x <;> simp [run,sweep,hi]


def subsets : List α → List (List α)
  | [] => [[]]
  | i :: xs => subsets xs ++ (subsets xs).map (List.cons i)

theorem filter_mem_subsets (f : α → Bool) (xs : List α) : xs.filter f ∈ subsets xs := by
  induction xs with
  | nil => simp [subsets]
  | cons i xs ih =>
    rw [subsets,List.mem_append,List.filter_cons]
    cases f i
    · exact Or.inl ih
    · exact Or.inr (List.mem_map.mpr ⟨_,ih,rfl⟩)

def coreTest (P : Table (Fin n)) : Bool :=
  (subsets (letters n)).any fun s => !s.isEmpty &&
    s.all fun i => ((P i).length == 2) && (P i).all fun j => decide (j ∈ s)

theorem coreTest_iff (P : Table (Fin n)) :
    coreTest P = true ↔ ∃ S : Fin n → Prop, (∃ i, S i) ∧
      ∀ i, S i → (P i).length = 2 ∧ ∀ j ∈ P i, S j := by
  simp only [coreTest,List.any_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    List.all_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨s,_,h,hs⟩
    have hn : s ≠ [] := fun he => by simp [he] at h
    exact ⟨fun i => i ∈ s,List.exists_mem_of_ne_nil _ hn,hs⟩
  · classical
    rintro ⟨S,⟨i,hi⟩,hs⟩
    let s := (letters n).filter (fun j => decide (S j))
    have mem (j) : j ∈ s ↔ S j := by simp [s,mem_letters]
    refine ⟨s,filter_mem_subsets _ _,?_,?_⟩
    · have ha := (mem i).mpr hi
      cases hs' : s with
      | nil => simp [hs'] at ha
      | cons => rfl
    · intro j hj
      obtain ⟨hl,hc⟩ := hs j ((mem j).mp hj)
      exact ⟨hl,fun k hk => (mem k).mpr (hc k hk)⟩

def hasEraser (P : Table (Fin n)) : Bool := (letters n).any fun i => (P i).isEmpty

theorem hasEraser_iff (P : Table (Fin n)) : hasEraser P = true ↔ ∃ i, P i = [] := by
  simp [hasEraser,List.any_eq_true,mem_letters]

def allEven (P : Table (Fin n)) : Bool := (letters n).all fun i => !(parity (P i))

theorem allEven_iff (P : Table (Fin n)) : allEven P = true ↔ ∀ i, parity (P i) = false := by
  simp [allEven,List.all_eq_true,mem_letters]

theorem some_bounded {P : Table (Fin n)} (h : allEven P = true) :
    (hasEraser P || coreTest P) = true ↔ ∃ i, Bounded P [i] := by
  rw [Bool.or_eq_true,hasEraser_iff,coreTest_iff]
  constructor
  · rintro (⟨i,hi⟩|⟨S,⟨i,hi⟩,hs⟩)
    · exact ⟨i,eraser_bounded hi⟩
    · exact ⟨i,core_bounded hs hi⟩
  · rintro ⟨i,hi⟩
    by_cases he : ∃ i, P i = []
    · exact Or.inl he
    have h2 (j : Fin n) : 2 ≤ (P j).length := by
      have hz : (P j).length ≠ 0 := fun hz => he ⟨j,List.length_eq_zero_iff.mp hz⟩
      have hp := (allEven_iff P).mp h j
      simp [parity] at hp
      omega
    exact Or.inr (closed_core h2 hi (by simp))

theorem even_zero_shift (h : ∀ i, parity (P i) = false) (x : Bool) (u : List α) :
    parity (sweep P x u) = false := by
  induction u generalizing x with
  | nil => rfl
  | cons i u ih => cases x <;> simp [sweep,parity_append,h,ih]

theorem even_II (h : ∀ i, parity (P i) = false) {i} (hi : Bounded P [i]) :
    HasClass P .II := by
  have aux (u : List α) (xs : List Bool) (he : parity u = false) :
      parity (run P u xs) = false := by
    induction xs generalizing u with
    | nil => exact he
    | cons x xs ih => exact ih _ (even_zero_shift h x u)
  intro m
  constructor
  · rintro ⟨u,hu⟩ j
    have ht := hu.2 (false :: List.replicate j false)
    simpa [run,aux _ _ (even_zero_shift h false u)] using ht.symm
  · intro hm
    cases hz : m 0
    · have eq : m = zero := by
        funext n
        cases n with
        | zero => exact hz
        | succ n => exact hm n
      rw [eq]
      exact spectrum_zero P
    · refine ⟨[i],hi,?_⟩
      rintro (_|⟨x,xs⟩)
      · simpa [run] using hz.symm
      · exact (aux _ _ (even_zero_shift h x [i])).trans (hm _).symm

theorem no_bounded_I (h : ¬ ∃ i, Bounded P [i]) : HasClass P .I := by
  intro m
  constructor
  · rintro ⟨w,hw⟩ j
    have he : w = [] := by
      apply Classical.byContradiction
      intro hn
      obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ hn
      exact h ⟨i,bounded_letters.mp hw.1 i hi⟩
    simpa [he] using (hw.2 (List.replicate j false)).symm
  · intro hm
    rw [show m = zero from funext hm]
    exact spectrum_zero P

def evenClass (P : Table (Fin n)) : Label :=
  if hasEraser P || coreTest P then .II else .I

theorem evenClass_correct {P : Table (Fin n)} (h : allEven P = true) :
    HasClass P (evenClass P) := by
  unfold evenClass
  split
  next hm =>
    obtain ⟨i,hi⟩ := (some_bounded h).mp hm
    exact even_II ((allEven_iff P).mp h) hi
  next hm => exact no_bounded_I (fun he => hm ((some_bounded h).mpr he))

end ClockSpectra.Prune

