import ClockSpectra.Interleaving

/-! An exact nine-token pulse and the corresponding minima for physical words.
    Four specific six-bit inputs suffice to identify both shortest products.
    The positive certificates, by contrast, cover every input history. -/

namespace ClockSpectra.Nine

abbrev A : Fin 3 := 0
abbrev B : Fin 3 := 1
abbrev E : Fin 3 := 2

def table : Table (Fin 3)
  | 0 => [A,B,E]
  | 1 => [A,E,A]
  | 2 => []

def W : List (Fin 3) := [A,A,B,A,A,A,B,A,B]

private def input (x y : Bool) : List Bool := [x,y,false,false,false,false]

private def finish (u v r s : List Bool) : List (List (Fin 3)) :=
  if u == input true false && v == input false false &&
     r == input true true && s == input false true then [[]] else []

private def hits : Nat → List Bool → List Bool → List Bool → List Bool → List (List (Fin 3))
  | 0, u,v,r,s => finish u v r s
  | n+1, u,v,r,s =>
    let next (i : Fin 3) := feed table (table i)
    finish u v r s ++
      ((hits n (next A u) (next A v) (next A r) (next A s)).map (A :: ·) ++
       (hits n (next B u) (next B v) (next B r) (next B s)).map (B :: ·))

set_option maxHeartbeats 2000000 in
private theorem exclusion :
    hits 9 (input false false) (input true false) (input false true) (input true true)
      = [W, W.reverse] := by
  decide +kernel

private theorem feed_append (u v : List (Fin 3)) (xs : List Bool) :
    feed table (u ++ v) xs = feed table v (feed table u xs) := by
  induction xs generalizing u v with
  | nil => rfl
  | cons x xs ih =>
    simp only [feed, parity_append, sweep_append, ih, Bool.xor_assoc]

private theorem feed_nil (xs : List Bool) : feed table [] xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [feed,sweep,ih]

/-- Every binary product passing the four probes appears in the
    tree of hits. The adjacency of outputs matches left-to-right words. -/
private theorem complete (w : List (Fin 3)) (n : Nat) (hlen : w.length ≤ n)
    (hE : ∀ i ∈ w, i ≠ E) (u v r s : List Bool)
    (hu : feed table (w.flatMap table) u = input true false)
    (hv : feed table (w.flatMap table) v = input false false)
    (hr : feed table (w.flatMap table) r = input true true)
    (hs : feed table (w.flatMap table) s = input false true) :
    w ∈ hits n u v r s := by
  induction w generalizing n u v r s with
  | nil =>
    simp only [List.flatMap_nil, feed_nil] at hu hv hr hs
    subst u v r s
    cases n
    · exact List.mem_singleton_self _
    · rw [hits]
      exact List.mem_append.mpr (Or.inl (List.mem_singleton_self _))
  | cons i w ih =>
    rw [List.forall_mem_cons] at hE
    simp only [List.flatMap_cons, feed_append] at hu hv hr hs
    rw [List.length_cons] at hlen
    cases n with
    | zero => omega
    | succ n =>
      have good := ih n (by omega) hE.2 _ _ _ _ hu hv hr hs
      rw [hits]
      apply List.mem_append.mpr
      apply Or.inr
      apply List.mem_append.mpr
      have hne := hE.1
      rcases show i = A ∨ i = B by unfold A B; unfold E at hne; omega with rfl | rfl
      · exact Or.inl (List.mem_map_of_mem good)
      · exact Or.inr (List.mem_map_of_mem good)

private theorem feed_zero {w : List (Fin 3)} (h : Realizes table w zero)
    (xs : List Bool) : feed table w xs = xs := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih =>
    rw [feed, show parity w = false from h.2 [], Bool.xor_false]
    exact congrArg (List.cons x) (ih (realizes_step h x))

private theorem feed_pulse {w : List (Fin 3)} (h : Realizes table w pulse) (x y : Bool) :
    feed table w (input x y) = input (!x) y := by
  have h' : Realizes table (sweep table x w) zero := realizes_step h x
  unfold input
  rw [feed,show parity w = true from h.2 [],Bool.xor_true,feed_zero h']

private theorem strip_erasers (w : List (Fin 3)) :
    (w.filter (· != E)).flatMap table = w.flatMap table := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    by_cases h : i = E
    · subst i
      simp [ih,show table E = [] by rfl]
    · simp [h,ih]

theorem shortest_candidates {w : List (Fin 3)} (hlen : w.length ≤ 9)
    (h : Realizes table (w.flatMap table) pulse) : w = W ∨ w = W.reverse := by
  let short := w.filter (· != E)
  have le : short.length ≤ w.length := List.length_filter_le _ _
  have noE : ∀ i ∈ short, i ≠ E := by
    intro i hi
    simpa using (List.mem_filter.mp hi).2
  have hs : Realizes table (short.flatMap table) pulse := by
    unfold short
    rw [strip_erasers]
    exact h
  have g := complete short 9 (Nat.le_trans le hlen) noE _ _ _ _
    (feed_pulse hs false false) (feed_pulse hs true false)
    (feed_pulse hs false true) (feed_pulse hs true true)
  rw [exclusion] at g
  have eq : short = W ∨ short = W.reverse := by simpa using g
  have len : short.length = 9 := by rcases eq with e | e <;> rw [e] <;> decide
  have full : short = w :=
    List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp
      (show short.length = w.length by omega))
  rw [← full]
  exact eq

/-! A closed set of three physical blocks certifies the two candidates. -/

private def p : List (Fin 3) := [A,B,A,A,B,A].flatMap table
private def q : List (Fin 3) := [B,A,A,B,A,A].flatMap table
private def j : List (Fin 3) := [A,A,B,A,A,B].flatMap table
private def isState (w : List (Fin 3)) : Prop := w = p ∨ w = q ∨ w = j

private theorem next {w : List (Fin 3)} (hw : isState w) (x : Bool) :
    isState (sweep table x w) := by
  rcases hw with rfl | rfl | rfl
  · cases x
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  · cases x
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
  · cases x
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

private theorem state_length {w : List (Fin 3)} (hw : isState w)
    (xs : List Bool) : (run table w xs).length = 18 := by
  induction xs generalizing w with
  | nil => rcases hw with rfl | rfl | rfl <;> rfl
  | cons x xs ih => exact ih (next hw x)

private theorem identity {w : List (Fin 3)} (hw : isState w) : Realizes table w zero :=
  ⟨⟨18,fun xs => Nat.le_of_eq (state_length hw xs)⟩,fun xs => by
    rw [parity,state_length hw xs]; rfl⟩

theorem pulse_W : Realizes table (W.flatMap table) pulse := by
  have hp := identity (w := p) (Or.inl rfl)
  have hq := identity (w := q) (Or.inr (Or.inl rfl))
  refine realizes_iff.mpr ⟨by decide, ?_⟩
  intro x
  cases x
  · exact realizes_add hp hq
  · exact hq

theorem pulse_reverse : Realizes table (W.reverse.flatMap table) pulse := by
  have hp := identity (w := p) (Or.inl rfl)
  have hj := identity (w := j) (Or.inr (Or.inr rfl))
  refine realizes_iff.mpr ⟨by decide, ?_⟩
  intro x
  cases x
  · exact realizes_add hj hp
  · exact hj

theorem short_product_iff {w : List (Fin 3)} (hlen : w.length ≤ 9) :
    Realizes table (w.flatMap table) pulse ↔ w = W ∨ w = W.reverse := by
  refine ⟨shortest_candidates hlen, ?_⟩
  rintro (rfl | rfl)
  · exact pulse_W
  · exact pulse_reverse

/-- The suffix cost of the pulse in this table is exactly nine. -/
theorem token_minimum : Minimum (TokenLength table pulse) 9 := by
  refine ⟨⟨W,rfl,pulse_W⟩,?_⟩
  rintro n ⟨w,rfl,hw⟩
  by_cases h : w.length ≤ 9
  · rcases shortest_candidates h hw with rfl | rfl <;> decide
  · omega

/-- The exact physical costs are 18 for a leading zero and 19 for a leading one. -/
theorem physical_minimum (a : Bool) :
    Minimum (ProgramLength table (prepend a pulse)) (18 + a.toNat) :=
  (minimum_with_eraser (P := table) (e := E) rfl a pulse _).mpr ⟨9,rfl,token_minimum⟩

theorem minimum19 : Minimum (ProgramLength table (prepend true pulse)) 19 :=
  physical_minimum true

theorem minimum18 : Minimum (ProgramLength table (prepend false pulse)) 18 :=
  physical_minimum false

/-- The two independent stripe choices characterize all four shortest
    physical words for the mask with initial zero. -/
theorem shortest18_iff {w : List (Fin 3)} (hlen : w.length = 18) :
    Realizes table w (prepend false pulse) ↔
      ∀ x, stripe x w = W ∨ stripe x w = W.reverse := by
  have bound (x : Bool) : (stripe x w).length ≤ 9 := by
    obtain ⟨h₀,h₁⟩ := stripe_lengths w
    cases x <;> omega
  constructor
  · intro h x
    apply (short_product_iff (bound x)).mp
    rw [← sweep_stripe]
    exact realizes_step h x
  · intro h
    refine realizes_iff.mpr ⟨by simp [parity,hlen,prepend], ?_⟩
    intro x
    rw [sweep_stripe]
    exact (short_product_iff (bound x)).mpr (h x)

end ClockSpectra.Nine
