import ClockSpectra.PruneMass

/-!
# Incidence restrictions on two accessible letters

Only occurrences of the two distinguished letters are counted. Other
letters, possibly erasers, do not enter the necessary inequalities.
-/
namespace ClockSpectra.Prune
variable {α : Type} [DecidableEq α] {P : Table α} {A B : α}

def mark (A : α) (i : α) : Nat := if i = A then 1 else 0

theorem mark_mass (A : α) (w : List α) : mass (mark A) w = w.count A := by
  induction w with
  | nil => simp [mass]
  | cons i w ih =>
    simp only [mass,ih,List.count_cons,beq_iff_eq,mark]
    omega

theorem diagonal_le (ha : Bounded P [A]) : (P A).count A ≤ 2 := by
  apply Nat.le_of_not_gt
  intro h
  have exp (i : α) (hi : 0 < mark A i) : 2 * mark A i < applyM P (mark A) i := by
    by_cases he : i = A
    · subst i
      simpa [applyM,mark_mass,show mark A A = 1 by simp [mark]] using h
    · simp [mark,he] at hi
  exact expands_unbounded exp (C := 1) (fun i => by unfold mark; split <;> decide)
    (i := A) (by simp [mark]) ha

/-- A positive edge between two critical singleton components makes the
upstream letter unavailable. A reverse edge is allowed as well. -/
theorem critical_edge (hab : A ≠ B) (ha : 2 ≤ (P A).count A) (hb : 2 ≤ (P B).count B)
    (hx : B ∈ P A) : ¬ Bounded P [A] := by
  have hy := List.count_pos_iff.mpr hx
  have hd : Drift P (mark B) (mark A) := by
    intro i
    simp only [applyM,mark_mass]
    by_cases hi : i = A
    · subst i
      simp [mark,hab,ha,show 1 ≤ (P A).count B from hy]
    by_cases hj : i = B
    · subst i
      simp [mark,Ne.symm hab,hb]
    simp [mark,hi,hj]
  exact drift_unbounded hd (C := 1) (fun i => by unfold mark; split <;> decide)
    (i := A) (by simp [mark])

def pairWeight (A B : α) (u v : Nat) (i : α) :=
  (if i = A then u else 0) + (if i = B then v else 0)

theorem pair_mass (A B : α) (u v : Nat) (w : List α) :
    mass (pairWeight A B u v) w = w.count A * u + w.count B * v := by
  induction w with
  | nil => simp [mass]
  | cons i w ih =>
    simp only [mass,ih,List.count_cons,beq_iff_eq,pairWeight,Nat.add_mul]
    split <;> split <;> simp only [Nat.zero_mul,Nat.one_mul] <;> omega

theorem pair_expansion (hab : A ≠ B) {u v : Nat} (hu : 0 < u)
    (ha : 2*u < (P A).count A*u + (P A).count B*v)
    (hb : 2*v < (P B).count A*u + (P B).count B*v) :
    ¬ Bounded P [A] := by
  have exp (i : α) (hi : 0 < pairWeight A B u v i) :
      2*pairWeight A B u v i < applyM P (pairWeight A B u v) i := by
    rw [applyM,pair_mass]
    by_cases he : i = A
    · subst i; simpa [pairWeight,hab] using ha
    by_cases he' : i = B
    · subst i; simpa [pairWeight,Ne.symm hab] using hb
    simp [pairWeight,he,he'] at hi
  exact expands_unbounded exp (C := u+v) (fun i => by
    unfold pairWeight
    split <;> split <;> omega) (i := A) (by simp [pairWeight,hab,hu])

/-- An integer witness for every failed principal minor of order two.
The choice (3x, 3(2-a)+1) inserts a gap between the two slopes. -/
private theorem slopes (a x y d : Nat) (h : (2-a)*(2-d) < x*y) :
    0 < 3*x ∧ 2*(3*x) < a*(3*x) + x*(3*(2-a)+1) ∧
      2*(3*(2-a)+1) < y*(3*x) + d*(3*(2-a)+1) := by
  have hx : 0 < x := Nat.pos_of_ne_zero (fun hz => by simp [hz] at h)
  have hy : 3*((2-a)*(2-d)) + 3 ≤ 3*(x*y) := by omega
  rw [Nat.mul_left_comm y, Nat.mul_comm y x,Nat.mul_left_comm a,
    Nat.mul_comm a x, Nat.mul_add x, Nat.mul_one, Nat.mul_left_comm x,
    Nat.mul_sub x, Nat.mul_comm x 2]
  refine ⟨by omega, by omega, ?_⟩
  rw [Nat.mul_add d,Nat.mul_one,Nat.mul_left_comm d,Nat.mul_comm d (2-a)]
  rw [Nat.mul_sub (2-a),Nat.mul_comm (2-a) 2] at hy
  omega

theorem minor_two (hab : A ≠ B) (ha : Bounded P [A]) :
    (P A).count B * (P B).count A ≤ (2-(P A).count A)*(2-(P B).count B) := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨hu,h₁,h₂⟩ := slopes _ _ _ _ h
  exact pair_expansion hab hu h₁ h₂ ha


theorem coupled_bounds (hab : A ≠ B) (ha : Bounded P [A]) (hx : B ∈ P A) (hy : A ∈ P B) :
    (P A).count A ≤ 1 ∧ (P B).count B ≤ 1 ∧
    (P A).count B ≤ 4 ∧ (P B).count A ≤ 4 := by
  have h := minor_two hab ha
  have hx' := List.count_pos_iff.mpr hx
  have hy' := List.count_pos_iff.mpr hy
  have h0 := Nat.mul_pos hx' hy'
  have h1 := Nat.le_mul_of_pos_right ((P A).count B) hy'
  have h2 := Nat.le_mul_of_pos_left ((P B).count A) hx'
  have h4 := Nat.mul_le_mul (show 2 - (P A).count A ≤ 2 by omega)
    (show 2 - (P B).count B ≤ 2 by omega)
  have ha' : (P A).count A ≤ 1 := by
    apply Nat.le_of_not_gt; intro hbad
    rw [show 2-(P A).count A = 0 by omega,Nat.zero_mul] at h
    omega
  have hb' : (P B).count B ≤ 1 := by
    apply Nat.le_of_not_gt; intro hbad
    rw [show 2-(P B).count B = 0 by omega,Nat.mul_zero] at h
    omega
  omega

/-- The five critical coupled shapes in the erasing-table reduction. -/
def criticalRows : List (Nat × Nat × Nat × Nat) :=
  [(1,1,1,1), (1,1,2,0), (1,2,1,0), (0,1,4,0), (0,2,2,0)]

/-- The exceptional subcritical row is the one with even determinant. -/
def shape (a x y d : Nat) : Prop :=
  (if x*y = (2-a)*(2-d) then
    (a,x,y,d) ∈ criticalRows ∨ (d,y,x,a) ∈ criticalRows
  else
    (a*d+x*y)%2 = 1 ∨ (a,x,y,d) = (0,1,2,0) ∨ (d,y,x,a) = (0,1,2,0))

instance (a x y d : Nat) : Decidable (shape a x y d) := by
  unfold shape; split <;> infer_instance

theorem coupled_shape (hab : A ≠ B) (ha : Bounded P [A]) (hx : B ∈ P A) (hy : A ∈ P B) :
    shape ((P A).count A) ((P A).count B) ((P B).count A) ((P B).count B) := by
  have finite : ∀ a d : Fin 2, ∀ x y : Fin 5, 0 < x.val → 0 < y.val →
      x.val*y.val ≤ (2-a.val)*(2-d.val) → shape a.val x.val y.val d.val := by decide +kernel
  obtain ⟨hb,hc,hd,he⟩ := coupled_bounds hab ha hx hy
  exact finite ⟨(P A).count A,by omega⟩ ⟨(P B).count B,by omega⟩
    ⟨(P A).count B,by omega⟩ ⟨(P B).count A,by omega⟩
    (List.count_pos_iff.mpr hx) (List.count_pos_iff.mpr hy) (minor_two hab ha)

end ClockSpectra.Prune

