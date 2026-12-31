import ClockSpectra.Streams

/-!
# Rigidity of one-sided production mass inequalities

The two child masses add to the total mass of all productions of the
current letters. At an extremal descendant, an inequality for this sum
propagates equality throughout the descendant tree. This avoids a choice
of stationary distribution for the bounded process.
-/

namespace ClockSpectra
variable {α : Type}

def mass (q : α → Nat) (w : List α) : Nat := (w.map q).sum

@[simp] theorem mass_nil (q : α → Nat) : mass q [] = 0 := rfl

@[simp] theorem mass_cons (q : α → Nat) (i : α) (w : List α) :
    mass q (i :: w) = q i + mass q w := by simp [mass]

@[simp] theorem mass_append (q : α → Nat) (u v : List α) :
    mass q (u ++ v) = mass q u + mass q v := by simp [mass]

/-- Each occurrence contributes to exactly one of the two stripes. -/
theorem mass_balance (P : Table α) (q : α → Nat) (w : List α) :
    mass q (sweep P false w) + mass q (sweep P true w) =
      mass (fun i => mass q (P i)) w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change mass q (P i ++ sweep P true w) + mass q (sweep P false w) = _
    rw [mass_append, mass_cons, ← ih]
    omega

theorem mass_twice (q : α → Nat) (w : List α) :
    mass (fun i => 2 * q i) w = 2 * mass q w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [mass_cons, mass_cons, ih]
    omega

theorem mass_le {f g : α → Nat} (h : ∀ i, f i ≤ g i) (w : List α) :
    mass f w ≤ mass g w := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons i w ih =>
    rw [mass_cons, mass_cons]
    exact Nat.add_le_add (h i) ih

/-- Equality of sums with a common direction of comparison is termwise. -/
theorem mass_eq_on_letters {f g : α → Nat} (h : ∀ i, f i ≤ g i) {w : List α}
    (heq : mass f w = mass g w) (i : α) (hi : i ∈ w) : f i = g i := by
  induction w with
  | nil => contradiction
  | cons j w ih =>
    rw [mass_cons, mass_cons] at heq
    have h₁ := h j
    have h₂ := mass_le h w
    rcases List.mem_cons.mp hi with rfl | hj
    · omega
    · exact ih (by omega) hj

theorem mass_bound {q : α → Nat} {C : Nat} (h : ∀ i, q i ≤ C) (w : List α) :
    mass q w ≤ w.length * C := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [mass_cons, List.length_cons, Nat.succ_mul, Nat.add_comm (q i)]
    exact Nat.add_le_add ih (h i)

/-- Add the masses of both index stripes before applying productions. -/
theorem stripe_mass (q : α → Nat) (w : List α) :
    mass q (stripe false w) + mass q (stripe true w) = mass q w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change mass q (i :: stripe true w) + mass q (stripe false w) = _
    rw [mass_cons,mass_cons,← ih]
    omega

theorem stripe_subset {i : α} {w : List α} (x : Bool) (h : i ∈ stripe x w) : i ∈ w := by
  induction w generalizing x with
  | nil => simp [stripe] at h
  | cons j w ih =>
    cases x
    · rcases List.mem_cons.mp (show i ∈ j :: stripe true w from h) with hj | hw
      · simp [hj]
      · exact List.mem_cons.mpr (Or.inr (ih true hw))
    · exact List.mem_cons.mpr (Or.inr (ih false h))

theorem production_occurrence {i j : α} {w : List α}
    (hi : i ∈ w) (hj : j ∈ P i) : ∃ x, j ∈ sweep P x w := by
  induction w with
  | nil => contradiction
  | cons k w ih =>
    rcases List.mem_cons.mp hi with rfl | hw
    · exact ⟨false,List.mem_append.mpr (Or.inl hj)⟩
    · obtain ⟨x,hx⟩ := ih hw
      cases x
      · exact ⟨true,hx⟩
      · exact ⟨false,List.mem_append.mpr (Or.inr hx)⟩

theorem run_one_more (P : Table α) (w : List α) (xs : List Bool) (x : Bool) :
    run P w (xs ++ [x]) = sweep P x (run P w xs) := by
  induction xs generalizing w with
  | nil => rfl
  | cons y ys ih => exact ih _

private theorem least_history (cost : List Bool → Nat) :
    ∃ xs, ∀ ys, cost xs ≤ cost ys := by
  suffices ∀ n, (∃ xs, cost xs = n) → ∃ xs, ∀ ys, cost xs ≤ cost ys from
    this (cost []) ⟨[],rfl⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro ⟨xs,rfl⟩
    by_cases h : ∃ ys, cost ys < cost xs
    · obtain ⟨ys,hy⟩ := h
      exact ih (cost ys) hy ⟨ys,rfl⟩
    · exact ⟨xs,fun ys => Nat.le_of_not_gt (fun lt => h ⟨ys,lt⟩)⟩

private theorem run_join (P : Table α) (w : List α) (xs ys : List Bool) :
    run P w (xs ++ ys) = run P (run P w xs) ys := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih => exact ih (sweep P x w)

/-- If the sum of costs at the two children never exceeds twice the
    parent's cost, all descendants of a minimizer have minimal cost. -/
private theorem flat_cost (P : Table α) (w : List α) (cost : List α → Nat)
    (h : ∀ xs, let v := run P w xs
               cost (sweep P false v) + cost (sweep P true v) ≤ 2 * cost v) :
    ∃ xs, cost (run P w xs) ≤ cost w ∧
      ∀ ys, cost (run P (run P w xs) ys) = cost (run P w xs) := by
  obtain ⟨xs,hxs⟩ := least_history (fun zs => cost (run P w zs))
  let m := cost (run P w xs)
  have aux : ∀ ys zs, cost (run P w zs) = m → cost (run P (run P w zs) ys) = m := by
    intro ys
    induction ys with
    | nil => exact fun _ heq => heq
    | cons x ys ih =>
      intro zs heq
      let v := run P w zs
      have lo (i : Bool) : m ≤ cost (sweep P i v) := by
        have h' := hxs (zs ++ [i])
        rw [run_join] at h'
        exact h'
      have h₀ := lo false
      have h₁ := lo true
      have hs : cost (sweep P false v) + cost (sweep P true v) ≤ 2 * m := by
        rw [← heq]
        exact h zs
      have hx : cost (sweep P x v) = m := by cases x <;> omega
      have step := ih (zs ++ [x])
      rw [run_join] at step
      exact step hx
  exact ⟨xs,hxs [],fun ys => aux ys xs rfl⟩

/-- The maximum can be chosen with a whole subtree at that same mass. -/
theorem mass_peak {P : Table α} {w : List α} {q : α → Nat}
    (hb : Bounded P w) {C : Nat} (hq : ∀ i, q i ≤ C)
    (h : ∀ i, 2*q i ≤ mass q (P i)) :
    ∃ xs, mass q w ≤ mass q (run P w xs) ∧
      ∀ ys, mass q (run P (run P w xs) ys) = mass q (run P w xs) := by
  obtain ⟨B,hB⟩ := hb
  have upper (xs : List Bool) : mass q (run P w xs) ≤ B*C :=
    Nat.le_trans (mass_bound hq _) (Nat.mul_le_mul_right C (hB xs))
  have step (xs : List Bool) : let v := run P w xs
      (B*C - mass q (sweep P false v)) + (B*C - mass q (sweep P true v)) ≤
      2 * (B*C - mass q v) := by
    have hi (i : Bool) : mass q (sweep P i (run P w xs)) ≤ B*C := by
      have hi := upper (xs ++ [i])
      rw [run_join] at hi
      exact hi
    have hm := mass_le h (run P w xs)
    rw [mass_twice, ← mass_balance] at hm
    have h₀ := hi false
    have h₁ := hi true
    dsimp only
    omega
  obtain ⟨xs,hmin,hxs⟩ := flat_cost P w (fun v => B*C - mass q v) step
  have h₀ := upper xs
  have hstart : mass q w ≤ B*C := upper []
  refine ⟨xs,by omega,fun ys => ?_⟩
  have h₁ := upper (xs ++ ys)
  rw [run_join] at h₁
  specialize hxs ys
  omega

/-- One-sided comparisons give a descendant subtree of constant mass. -/
theorem mass_flat {P : Table α} {w : List α} {q : α → Nat}
    (hb : Bounded P w) {C : Nat} (hq : ∀ i, q i ≤ C)
    (hs : (∀ i, 2*q i ≤ mass q (P i)) ∨ (∀ i, mass q (P i) ≤ 2*q i)) :
    ∃ xs, ∀ ys, mass q (run P (run P w xs) ys) = mass q (run P w xs) := by
  rcases hs with h | h
  · obtain ⟨xs,_,hx⟩ := mass_peak hb hq h
    exact ⟨xs,hx⟩
  · obtain ⟨xs,_,hx⟩ := flat_cost P w (mass q) (fun _ => by
      dsimp only
      rw [mass_balance, ← mass_twice]
      exact mass_le h _)
    exact ⟨xs,hx⟩

/-- Rigidity holds locally on the letters below any constant-mass word. -/
theorem mass_eq_reachable {P : Table α} {w : List α} {q : α → Nat}
    (hs : (∀ i, 2*q i ≤ mass q (P i)) ∨ (∀ i, mass q (P i) ≤ 2*q i))
    (hw : ∀ ys, mass q (run P w ys) = mass q w)
    {ys : List Bool} {i : α} (hi : i ∈ run P w ys) :
    mass q (P i) = 2*q i := by
  let v := run P w ys
  have children (x : Bool) : mass q (sweep P x v) = mass q v := by
    have hc := hw (ys ++ [x])
    rw [run_join] at hc
    exact hc.trans (hw ys).symm
  have eq : mass (fun i => mass q (P i)) v = mass (fun i => 2*q i) v := by
    rw [← mass_balance, mass_twice, children, children]
    omega
  rcases hs with h | h
  · exact (mass_eq_on_letters h eq.symm i hi).symm
  · exact mass_eq_on_letters h eq i hi

theorem mass_positive {q : α → Nat} {w : List α} (h : 0 < mass q w) :
    ∃ i ∈ w, 0 < q i := by
  induction w with
  | nil => contradiction
  | cons i w ih =>
    rw [mass_cons] at h
    by_cases hi : 0 < q i
    · exact ⟨i,by simp,hi⟩
    obtain ⟨j,hj,hp⟩ := ih (by omega)
    exact ⟨j,by simp [hj],hp⟩

/-- The common maximum principle for the primitive and persistent branches.
The positive closed support lies among descendants of the given word. -/
theorem peak_support {P : Table α} {w : List α} {q : α → Nat}
    (hb : Bounded P w) {B : Nat} (bound : ∀ i, q i ≤ B)
    (mono : ∀ i, 2*q i ≤ mass q (P i)) (hp : 0 < mass q w) :
    ∃ C : α → Prop, (∀ i, C i → ∀ j ∈ P i, C j) ∧
      (∀ i, C i → mass q (P i) = 2 * q i) ∧ (∃ i, C i ∧ 0 < q i) ∧
      (∀ i, C i → ∃ xs, i ∈ run P w xs) := by
  obtain ⟨xs,hle,hx⟩ := mass_peak hb bound mono
  let C (i : α) := ∃ ys, i ∈ run P (run P w xs) ys
  obtain ⟨k,hk,hk'⟩ := mass_positive (Nat.lt_of_lt_of_le hp hle)
  refine ⟨C,?_,?_,⟨k,⟨[],hk⟩,hk'⟩,?_⟩
  · rintro i ⟨ys,hi⟩ j hj
    obtain ⟨x,he⟩ := production_occurrence hi hj
    exact ⟨ys ++ [x],by rw [run_one_more]; exact he⟩
  · rintro i ⟨ys,hi⟩
    exact mass_eq_reachable (Or.inl mono) hx hi
  · rintro i ⟨ys,hi⟩
    exact ⟨xs ++ ys,by rw [run_join]; exact hi⟩

/-- Every letter must occur somewhere below every descendant. The
    comparison then holds with equality on every individual production. -/
theorem mass_rigidity {P : Table (Fin 3)} {w : List (Fin 3)}
    (hb : Bounded P w)
    (hreach : ∀ xs i, ∃ ys, i ∈ run P (run P w xs) ys)
    (q : Fin 3 → Nat)
    (hs : (∀ i, 2*q i ≤ mass q (P i)) ∨ (∀ i, mass q (P i) ≤ 2*q i)) :
    ∀ i, mass q (P i) = 2*q i := by
  have hq : ∀ i, q i ≤ q 0 + q 1 + q 2 := by
    intro i
    rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl <;> omega
  obtain ⟨xs,hxs⟩ := mass_flat hb hq hs
  intro i
  obtain ⟨ys,hi⟩ := hreach xs i
  exact mass_eq_reachable hs hxs hi

end ClockSpectra
