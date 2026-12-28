import SerialTag32.Cells

/-! Active ticks. The definitions of update and pulseEnd use only bits.
The proofs reduce the three remaining passes to those recurrences. -/
namespace SerialTag32
open Letter

def dBody : List Item → Word
  | [] => []
  | .clock i :: xs => dP i :: dP i :: dBody xs
  | .selected false :: xs => dA true :: dA false :: dBody xs
  | .selected true :: xs => E :: dA true :: dA false :: dBody xs
  | .passive i :: xs => dA i :: dG i :: dBody xs

def pulseEnd : Bool → List Item → Bool
  | p, [] => p
  | p, .clock _ :: xs | p, .passive _ :: xs => pulseEnd p xs
  | p, .selected i :: xs => pulseEnd (p ^^ i) xs

/-- On a passive cell, prefix one chooses duplication or filtering.
The filtered cell contributes one output bit exactly when its input is one. -/
def passiveBits (p q i : Bool) : List Cell :=
  if p then
    if q then [.data i, .data i] else if i then [.data true] else []
  else [.data (i ^^ q)]

def update : Bool → Bool → List Item → List Cell
  | _, _, [] => []
  | p, q, .clock i :: xs => .clock i :: update p q xs
  | p, q, .selected i :: xs =>
    .data (!(p ^^ i ^^ q)) :: update (p ^^ i) q xs
  | p, q, .passive i :: xs => passiveBits p q i ++ update p q xs

/-- The last pass must inspect every pair on the same side. -/
def sides : Bool → List Item → Word
  | _, [] => []
  | p, .clock i :: xs => lP i :: lP i :: sides p xs
  | p, .selected i :: xs =>
    lA (!(p ^^ i)) :: lA (p ^^ i) :: sides (p ^^ i) xs
  | false, .passive i :: xs => lA i :: lA (!i) :: sides false xs
  | true, .passive i :: xs => prod (dG i) ++ sides true xs

theorem readOdd (xs : List Item) : scan true (pairs xs) = dBody xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> rename_i i <;> cases i <;> simp [scan, pairs, dBody, ih, prod]

theorem d_clean (xs : List Item) : clean (dBody xs) := by
  induction xs with
  | nil => simp [clean, dBody]
  | cons x xs ih =>
    cases x <;> rename_i i <;> cases i <;> simp [dBody, clean_cons, ih]

theorem d_parity (p : Bool) (xs : List Item) :
    parity p (dBody xs) = pulseEnd p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> rename_i i <;> cases i <;> cases p <;>
      simp [parity, dBody, pulseEnd, ih]

theorem d_scan (p : Bool) (xs : List Item) : scan p (dBody xs) = sides p xs := by
  induction xs generalizing p with
  | nil => cases p <;> rfl
  | cons x xs ih =>
    cases x <;> rename_i i <;> cases i <;> cases p <;>
      simp [scan, dBody, sides, prod, ih]

theorem sides_clean (p : Bool) (xs : List Item) : clean (sides p xs) := by
  induction xs generalizing p with
  | nil => simp [sides, clean]
  | cons x xs ih =>
    cases x <;> rename_i i <;> cases i <;> cases p <;>
      simp [sides, prod, clean_cons, ih]

theorem sides_nonempty {xs : List Item} (h : xs ≠ []) :
    sides false xs ≠ [] := by
  cases xs with
  | nil => contradiction
  | cons x _ => cases x <;> simp [sides]

theorem sides_even (p q : Bool) (xs : List Item) : parity q (sides p xs) = q := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> rename_i i <;> cases i <;> cases p <;>
      simp [parity, sides, prod, ih]

theorem sides_scan (p q : Bool) (xs : List Item) :
    scan q (sides p xs) = body (update p q xs) := by
  induction xs generalizing p with
  | nil => cases q <;> rfl
  | cons x xs ih =>
    cases x <;> rename_i i <;> cases i <;> cases p <;> cases q <;>
      simp [scan, sides, prod, update, passiveBits, body, ih]

theorem finishActive (xs : List Item) (hne : xs ≠ []) :
    Progress (X :: pairs xs)
      (work (pulseEnd false xs) (update false (pulseEnd false xs) xs)) := by
  have hp : pairs xs ≠ [] := by
    intro hh
    have he := pairs_length xs
    rw [hh] at he
    apply hne
    apply List.length_eq_zero_iff.mp
    simp at he
    omega
  have first := singlePass X (pairs xs) hp (by decide) (pairs_clean xs)
  rw [pairs_even, readOdd] at first
  have second := pairPass D E _ (by decide) (by decide) (d_clean xs)
  rw [d_parity, d_scan] at second
  cases eq : pulseEnd false xs <;> rw [eq] at second
  · have third := pairPass R L _ (by decide) (by decide) (sides_clean false xs)
    rw [sides_even, sides_scan] at third
    exact (first.trans second).trans third
  · have third := singlePass L _ (sides_nonempty hne) (by decide) (sides_clean false xs)
    rw [sides_even, sides_scan] at third
    exact (first.trans second).trans third

theorem active (cs : List Cell) (h : Bool) (ha : clockEnd false cs = true) :
    let xs := align false cs
    let q := pulseEnd false xs
    Progress (work h cs) (work q (update false q xs)) := by
  have ne : align false cs ≠ [] := by
    intro he
    have hn := align_length false cs
    rw [he] at hn
    have : cs = [] := List.length_eq_zero_iff.mp hn.symm
    subst cs
    contradiction
  exact (startActive cs h ha).trans (finishActive _ ne)

end SerialTag32
