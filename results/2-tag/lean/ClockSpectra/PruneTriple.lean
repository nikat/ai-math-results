import ClockSpectra.PrunePairs
import ClockSpectra.PruneEven

/-!
# Ternary determinant tests

Row sums of the adjugate of 2I − M give a single executable vector.
When the proper principal minors are nonnegative, the sign of the
determinant decides whether this vector contracts, is fixed up to the
factor two, or certifies growth. Only natural numbers are used.
-/
namespace ClockSpectra.Prune

abbrev Rules := Table (Fin 3)

def entry (P : Rules) (i j : Fin 3) := (P i).count j
def gap (P : Rules) (i : Fin 3) := 2 - entry P i i
def minor (P : Rules) (i j : Fin 3) :=
  gap P i * gap P j - entry P i j * entry P j i

def positiveTerm (P : Rules) := gap P 0 * gap P 1 * gap P 2
def negativeTerms (P : Rules) :=
  gap P 0 * entry P 1 2 * entry P 2 1 +
  gap P 1 * entry P 0 2 * entry P 2 0 +
  gap P 2 * entry P 0 1 * entry P 1 0 +
  entry P 0 1 * entry P 1 2 * entry P 2 0 +
  entry P 0 2 * entry P 2 1 * entry P 1 0

def rowWeight (P : Rules) (i j k : Fin 3) :=
  minor P j k +
  entry P i j * (gap P k + entry P j k) +
  entry P i k * (gap P j + entry P k j)

def adjWeight (P : Rules) : Fin 3 → Nat
  | 0 => rowWeight P 0 1 2
  | 1 => rowWeight P 1 2 0
  | 2 => rowWeight P 2 0 1

def Proper (P : Rules) : Prop :=
  (∀ i, entry P i i ≤ 2) ∧ ∀ i j, i ≠ j →
    entry P i j * entry P j i ≤ gap P i * gap P j

theorem proper_of_bounded {P : Rules} (h : ∀ i, Bounded P [i]) : Proper P :=
  ⟨fun i => diagonal_le (h i),fun i _ hn => minor_two hn (h i)⟩

theorem mass_three (q : Fin 3 → Nat) (w : List (Fin 3)) :
    mass q w = w.count 0 * q 0 + w.count 1 * q 1 + w.count 2 * q 2 := by
  induction w with
  | nil => simp [mass]
  | cons i w ih =>
    simp only [mass,ih,List.count_cons,beq_iff_eq,Nat.add_mul]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> simp <;> omega

private theorem adj_row (a b c x y z u v t p q r : Nat)
    (hp : p + u*t = b*c) (hq : q + v*y = c*a) (hr : r + x*z = a*b) :
    a*(p + x*(c+u) + y*(b+t)) + (a*u*t+b*v*y+c*x*z+x*u*v+y*t*z) =
      x*(q + u*(a+v) + z*(c+y)) + y*(r + v*(b+x) + t*(a+z)) + a*b*c := by
  grind

private theorem aux_row (P : Rules) (h : Proper P) (i j k : Fin 3)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
    gap P i * rowWeight P i j k +
      (gap P i * entry P j k * entry P k j + gap P j * entry P k i * entry P i k +
        gap P k * entry P i j * entry P j i + entry P i j * entry P j k * entry P k i +
        entry P i k * entry P k j * entry P j i) =
      entry P i j * rowWeight P j k i + entry P i k * rowWeight P k i j +
        gap P i * gap P j * gap P k :=
  adj_row _ _ _ _ _ _ _ _ _ _ _ _ (Nat.sub_add_cancel (h.2 _ _ jk))
    (Nat.sub_add_cancel (h.2 _ _ ki)) (Nat.sub_add_cancel (h.2 _ _ ij))

theorem adj_balance (P : Rules) (h : Proper P) (i : Fin 3) :
    2*adjWeight P i + negativeTerms P =
      applyM P (adjWeight P) i + positiveTerm P := by
  rw [applyM,mass_three]
  change _ = (entry P i 0 * adjWeight P 0 + entry P i 1 * adjWeight P 1 +
    entry P i 2 * adjWeight P 2) + _
  have he : gap P i + entry P i i = 2 := Nat.sub_add_cancel (h.1 i)
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · have ha := aux_row P h 0 1 2 (by decide) (by decide) (by decide)
    simp only [negativeTerms,positiveTerm,adjWeight]
    grind
  · have ha := aux_row P h 1 2 0 (by decide) (by decide) (by decide)
    simp only [negativeTerms,positiveTerm,adjWeight]
    grind
  · have ha := aux_row P h 2 0 1 (by decide) (by decide) (by decide)
    simp only [negativeTerms,positiveTerm,adjWeight]
    grind


theorem positive_determinant {P : Rules} (h : Proper P)
    (he : ∀ i, P i ≠ []) (hp : negativeTerms P < positiveTerm P) :
    HasClass P .I := by
  apply contracting_class (q := adjWeight P)
  · intro i _
    have := adj_balance P h i
    omega
  · exact fun i _ => he i

private theorem mass_eq_zero {α : Type} {q : α → Nat} (w : List α)
    (hz : ∀ i ∈ w, q i = 0) : mass q w = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [mass,hz i (by simp),ih (fun j hj => hz j (by simp [hj])),Nat.zero_add]

theorem negative_determinant {P : Rules} (h : Proper P)
    (hn : positiveTerm P < negativeTerms P) (i : Fin 3) : ¬ Bounded P [i] := by
  have ha (j : Fin 3) : 2*adjWeight P j < applyM P (adjWeight P) j := by
    have := adj_balance P h j
    omega
  intro hb
  have hz : applyM P (adjWeight P) i = 0 := by
    apply mass_eq_zero
    intro j hj
    apply Nat.eq_zero_of_not_pos
    intro hp
    exact expands_unbounded (P := P) (fun k _ => ha k)
      (fun k => mass_member (mem_letters k) (adjWeight P)) hp (bounded_closed hb hj)
  specialize ha i
  omega

theorem determinant_nonnegative {P : Rules} (hb : ∀ i, Bounded P [i]) :
    negativeTerms P ≤ positiveTerm P :=
  Nat.le_of_not_gt (fun hn => negative_determinant (proper_of_bounded hb) hn 0 (hb 0))

theorem critical_vector {P : Rules} (h : Proper P)
    (hc : positiveTerm P = negativeTerms P) (i : Fin 3) :
    applyM P (adjWeight P) i = 2*adjWeight P i := by
  have := adj_balance P h i
  omega

/-- Every nonerasing ternary table with all letters available and
a nonzero mask satisfies the equality case of the determinant test. -/
theorem determinant_zero {P : Rules} (he : ∀ i, P i ≠ [])
    (hb : ∀ i, Bounded P [i]) {m : Mask} (hm : spectrum P m) (hne : m ≠ zero) :
    positiveTerm P = negativeTerms P := by
  have h := determinant_nonnegative hb
  apply Nat.le_antisymm _ h
  apply Nat.le_of_not_gt
  intro hp
  have hz := (positive_determinant (proper_of_bounded hb) he hp m).mp hm
  exact hne (funext hz)

/-- A fixed vector is checked directly, so the positive branch does not
need separate preconditions for the signs of the smaller minors. -/
def detClassI (P : Rules) : Bool :=
  checkContraction P (adjWeight P) ||
    ((letters 3).all (fun i => decide (entry P i i ≤ 2)) &&
    (letters 3).all (fun i => (letters 3).all fun j =>
      decide (i ≠ j → entry P i j * entry P j i ≤ gap P i * gap P j)) &&
    decide (positiveTerm P < negativeTerms P))

theorem detClassI_sound {P : Rules} (h : detClassI P = true) : HasClass P .I := by
  simp only [detClassI,Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq,mem_letters,forall_const] at h
  rcases h with ht | ⟨⟨hd,hm⟩,hn⟩
  · exact checkContraction_sound ht
  · exact no_bounded_I (fun ⟨i,hi⟩ => negative_determinant ⟨hd,hm⟩ hn i hi)

end ClockSpectra.Prune

