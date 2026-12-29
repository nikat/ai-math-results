import ClockSpectra.PeriodGrade3

/-!
# Recognizing a shift by finite closure

Track the physical residual and the candidate carry3 together. Search
until the set of reachable pairs is closed under both input bits.
Testing their root flips then decides equality on all streams.
-/
namespace ClockSpectra.PeriodTable
open Profile Same

abbrev State := List (Fin 3) × Int

def nextState (P : Rules) (s : State) (x : Bool) : State :=
  (sweep P (true ^^ x) s.1, carry3 s.2 x)

def seen (P : Rules) (s : State) : Nat → List State
  | 0 => [s]
  | n+1 =>
      let L := seen P s n
      (L ++ L.flatMap fun t => [nextState P t false,nextState P t true]).eraseDups

variable {P : Rules} {s t : State} {n : Nat}

theorem mem_seen :
    t ∈ seen P s (n+1) ↔ t ∈ seen P s n ∨
      ∃ a ∈ seen P s n, ∃ x, t = nextState P a x := by
  simp [seen,List.mem_flatMap,Bool.exists_bool]

theorem seen_start (P : Rules) (s : State) (n : Nat) : s ∈ seen P s n := by
  induction n with
  | zero => simp [seen]
  | succ n ih => exact mem_seen.mpr (.inl ih)

theorem seen_mono (P : Rules) (s : State) (n : Nat) : seen P s n ⊆ seen P s (n+1) :=
  fun _ h => mem_seen.mpr (.inl h)

theorem carry_bound (i : Int) (x : Bool) (h : i.natAbs ≤ 3) : (carry3 i x).natAbs ≤ 3 := by
  cases x <;> by_cases e : i % 2 = 1 <;> simp [carry3,digit,e] <;> omega

theorem seen_bound {B : Nat}
    (hb : ∀ xs, (run P s.1 xs).length ≤ B) (hi : s.2.natAbs ≤ 3)
    (ht : t ∈ seen P s n) : (∀ xs, (run P t.1 xs).length ≤ B) ∧ t.2.natAbs ≤ 3 := by
  induction n generalizing t with
  | zero =>
    simp [seen] at ht
    subst t
    exact ⟨hb,hi⟩
  | succ n ih =>
    rcases mem_seen.mp ht with h|⟨a,ha,x,rfl⟩
    · exact ih h
    · obtain ⟨h,k⟩ := ih ha
      exact ⟨fun xs => h ((true ^^ x) :: xs),carry_bound _ _ k⟩

def closed (P : Rules) (s : State) (n : Nat) : Bool :=
  decide (seen P s (n+1) ⊆ seen P s n)

theorem closure_exists (hb : Bounded P s.1) (hi : s.2.natAbs ≤ 3) :
    ∃ n, closed P s n = true := by
  obtain ⟨B,hb⟩ := hb
  let allStates : List State := (Cost.words B).flatMap (fun w => [(w,-3),(w,-2),(w,-1),(w,0),(w,1),(w,2),(w,3)])
  have bound (n : Nat) : seen P s n ⊆ allStates := by
    intro t ht
    obtain ⟨h,k⟩ := seen_bound hb hi ht
    refine List.mem_flatMap.mpr ⟨t.1,Cost.in_words (h []),?_⟩
    rcases t with ⟨w,i⟩
    change i.natAbs ≤ 3 at k
    simp
    omega
  apply Classical.byContradiction
  intro hc
  have large (n : Nat) : ∃ L : List State, L.Nodup ∧ L ⊆ seen P s n ∧ L.length = n := by
    induction n with
    | zero => exact ⟨[],by simp⟩
    | succ n ih =>
      obtain ⟨L,hL,h,e⟩ := ih
      have more : ∃ a ∈ seen P s (n+1), a ∉ seen P s n := by
        apply Classical.byContradiction
        intro h'
        have sub : seen P s (n+1) ⊆ seen P s n := by
          intro a ha
          exact Classical.byContradiction (fun k => h' ⟨a,ha,k⟩)
        exact hc ⟨n,decide_eq_true sub⟩
      obtain ⟨a,ha,k⟩ := more
      refine ⟨a::L,List.nodup_cons.mpr ⟨fun h' => k (h h'),hL⟩,?_,by simp [e]⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact ha
      · exact seen_mono _ _ _ (h hb)
  obtain ⟨L,hL,h,e⟩ := large (allStates.length+1)
  have := hL.length_le_of_subset (h.trans (bound _))
  omega

def Valid (P : Rules) (s : State) : Prop := op P true s.1 = T3 s.2

theorem valid_step (h : Valid P s) (x : Bool) :
    parity s.1 = digit s.2 ∧ Valid P (nextState P s x) := by
  have he (p : Mask) := congrFun (show op P true s.1 = T3 s.2 from h) (prepend x p)
  simp only [op_step,T3_step] at he
  have hr := (prepend_eq (he zero)).1
  refine ⟨?_,funext fun p => (prepend_eq (he p)).2⟩
  cases x <;> simpa using hr

theorem seen_valid (h : Valid P s) (ht : t ∈ seen P s n) : Valid P t := by
  induction n generalizing t with
  | zero => simp [seen] at ht; exact ht.symm ▸ h
  | succ n ih =>
    rcases mem_seen.mp ht with h|⟨a,ha,x,rfl⟩
    · exact ih h
    · exact (valid_step (ih ha) x).2

def roots (L : List State) : Bool := L.all fun t => parity t.1 == digit t.2

theorem closed_correct (hc : closed P s n = true) : roots (seen P s n) = true ↔ Valid P s := by
  constructor
  · intro h
    have hs : seen P s (n+1) ⊆ seen P s n := of_decide_eq_true hc
    have valid (a : State) (ha : a ∈ seen P s n) : Valid P a := by
      unfold Valid
      funext p k
      induction k generalizing a p with
      | zero =>
        have eq := beq_iff_eq.mp (List.all_eq_true.mp h a ha)
        rw [show p = prepend (p 0) (shift p) by funext j; cases j <;> rfl,
          op_step,T3_step,eq]
        rfl
      | succ k ih =>
        have hn : nextState P a (p 0) ∈ seen P s n :=
          hs (mem_seen.mpr (.inr ⟨a,ha,p 0,rfl⟩))
        rw [show p = prepend (p 0) (shift p) by funext j; cases j <;> rfl,
          op_step,T3_step]
        exact ih _ hn (shift p)
    exact valid s (seen_start ..)
  · intro h
    exact List.all_eq_true.mpr (fun _ ht =>
      beq_iff_eq.mpr (valid_step (seen_valid h ht) false).1)

/-- A terminating shift test on physically bounded states. -/
def test (P : Rules) (s : State) (hb : Bounded P s.1) (hi : s.2.natAbs ≤ 3) : Bool :=
  roots (seen P s (NonErase.seek _ (closure_exists hb hi)).val)

theorem test_correct (hb : Bounded P s.1) (hi : s.2.natAbs ≤ 3) :
    test P s hb hi = true ↔ Valid P s :=
  closed_correct (NonErase.seek _ (closure_exists hb hi)).property

abbrev Small := {i : Int // i.natAbs ≤ 3}
def candidates : List Small :=
  [⟨0,by decide⟩,⟨3,by decide⟩,⟨-3,by decide⟩,⟨1,by decide⟩,
   ⟨-1,by decide⟩,⟨2,by decide⟩,⟨-2,by decide⟩]

theorem mem_candidates (i : Small) : i ∈ candidates := by
  have := i.property
  simp [candidates,Subtype.ext_iff]
  omega

def offset? (P : Rules) (w : List (Fin 3)) (hb : Bounded P w) : Option Int :=
  (candidates.find? fun i => test P (w,i.val) hb i.property).map Subtype.val

theorem offset_sound {w : List (Fin 3)} {hb : Bounded P w}
    (h : (offset? P w hb).isSome = true) :
    op P true w = T3 ((offset? P w hb).getD 0) := by
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp h
  rw [hv]
  obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp hv
  have ht := List.find?_some hi
  exact (test_correct (s:=(w,i.val)) hb i.property).mp ht

theorem offset_complete {w : List (Fin 3)} (hb : Bounded P w)
    {i : Int} (hi : i.natAbs ≤ 3) (h : op P true w = T3 i) :
    (offset? P w hb).isSome = true := by
  cases he : offset? P w hb with
  | some _ => rfl
  | none =>
    have hn := List.find?_eq_none.mp (Option.map_eq_none_iff.mp he) _ (mem_candidates ⟨i,hi⟩)
    exact False.elim (hn ((test_correct hb hi (s:=(w,i))).mpr h))

end ClockSpectra.PeriodTable
