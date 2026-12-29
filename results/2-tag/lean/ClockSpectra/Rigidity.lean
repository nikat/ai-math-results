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
    ∃ xs, ∀ ys, cost (run P (run P w xs) ys) = cost (run P w xs) := by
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
  exact ⟨xs,fun ys => aux ys xs rfl⟩

/-- One-sided comparisons give a descendant subtree of constant mass.
    In the increasing case, minimize the distance to a global upper bound. -/
theorem mass_flat {P : Table α} {w : List α} {q : α → Nat}
    (hb : Bounded P w) {C : Nat} (hq : ∀ i, q i ≤ C)
    (hs : (∀ i, 2*q i ≤ mass q (P i)) ∨ (∀ i, mass q (P i) ≤ 2*q i)) :
    ∃ xs, ∀ ys, mass q (run P (run P w xs) ys) = mass q (run P w xs) := by
  rcases hs with h | h
  · obtain ⟨B,hB⟩ := hb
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
    obtain ⟨xs,hxs⟩ := flat_cost P w (fun v => B*C - mass q v) step
    refine ⟨xs,fun ys => ?_⟩
    have h₀ := upper xs
    have h₁ := upper (xs ++ ys)
    rw [run_join] at h₁
    specialize hxs ys
    omega
  · apply flat_cost P w (mass q)
    intro xs
    dsimp only
    rw [mass_balance, ← mass_twice]
    exact mass_le h _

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
  let v := run P (run P w xs) ys
  have children (x : Bool) : mass q (sweep P x v) = mass q v := by
    have hc := hxs (ys ++ [x])
    rw [run_join] at hc
    exact hc.trans (hxs ys).symm
  have eq : mass (fun i => mass q (P i)) v = mass (fun i => 2*q i) v := by
    rw [← mass_balance, mass_twice, children, children]
    omega
  rcases hs with h | h
  · exact (mass_eq_on_letters h eq.symm i hi).symm
  · exact mass_eq_on_letters h eq i hi

end ClockSpectra
