import ClockSpectra.TraceWords

/-! A copying symbol 0 and two rows indexed by Boolean labels. In
each row one source position lies on each stripe. Offsets are measured
relative to the first position, with one subtracted for the carry. -/
namespace ClockSpectra.EqualAffine

abbrev W := List (Fin 3)
abbrev Rules := Table (Fin 3)
abbrev L := Fin 3
def letter (r : Bool) : L := if r then 2 else 1
def row (P : Rules) (r : Bool) : W := P (letter r)
def offset (P : Rules) (r : Bool) : Int := ((row P r).length : Int) - 2
def bit (P : Rules) (r c : Bool) : Bool := decide (letter c ∈ stripe false (row P r))
def part (P : Rules) (r c : Bool) := stripe (!bit P r c) (row P r)
def left (P : Rules) (r c : Bool) := (part P r c).idxOf (letter c)
def right (P : Rules) (r c : Bool) := (part P r c).length - left P r c - 1
def pos (P : Rules) (r c : Bool) : Int := 2 * (left P r c : Int) - (bit P r c).toNat
def pieces (i : L) (l u : Nat) : W := List.replicate l 0 ++ [i] ++ List.replicate u 0

def checkRows (P : Rules) : Bool :=
  decide (P 0 = [0] ∧
    (∀ r, bit P r true = !bit P r false) ∧
    (∀ r c, part P r c = pieces (letter c) (left P r c) (right P r c)) ∧
    (∀ r c, pos P r c + 2 * (right P r c : Int) +
      ((bit P r c ^^ parity (row P r)).toNat : Int) = offset P r))

structure Layout (P : Rules) : Prop where
  copy : P 0 = [0]
  flip : ∀ r, bit P r true = !bit P r false
  shape : ∀ r c, part P r c = pieces (letter c) (left P r c) (right P r c)
  len : ∀ r c, pos P r c + 2 * (right P r c : Int) +
      ((bit P r c ^^ parity (row P r)).toNat : Int) = offset P r

variable {P : Rules}

theorem layout (h : checkRows P = true) : Layout P := by
  unfold checkRows at h
  obtain ⟨hc,hf,hs,hl⟩ := of_decide_eq_true h
  exact ⟨hc,hf,hs,hl⟩

theorem Layout.either (h : Layout P) (r x : Bool) : ∃ c, bit P r c = x := by
  by_cases e : bit P r false = x
  · exact ⟨false,e⟩
  · refine ⟨true,?_⟩
    rw [h.flip]
    cases x <;> simp_all

def arity (u : W) := u.count 1 + u.count 2
@[simp] theorem arity_cat (u v : W) : arity (u++v) = arity u + arity v := by
  simp only [arity,List.count_append]; omega

@[simp] theorem arity_pieces (r : Bool) (l u : Nat) :
    arity (pieces (letter r) l u) = 1 := by
  cases r <;> simp [pieces,letter,arity,List.count_replicate]

def child (P : Rules) (w : W) (x : Bool) := stripe x (w.flatMap P)

theorem Layout.rowArity (h : Layout P) (i : L) (x : Bool) :
    arity (stripe x (P i)) = arity [i] := by
  rcases (show i = 0 ∨ ∃ r, i = letter r by
    exact (by decide : ∀ i : L, i = 0 ∨ ∃ r, i = letter r) i) with rfl|⟨r,rfl⟩
  · rw [h.copy];cases x <;> rfl
  obtain ⟨c,he⟩ := h.either r (!x)
  have hs := h.shape r c
  unfold part row at hs
  rw [he,Bool.not_not] at hs
  rw [hs,arity_pieces]
  cases r <;> rfl

theorem Layout.arity_child (h : Layout P) (w : W) (x : Bool) :
    arity (child P w x) = arity w := by
  unfold child
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    rw [List.flatMap_cons,Trace.stripe_append,arity_cat,h.rowArity,ih]
    exact (arity_cat [i] w).symm

theorem Layout.growth (h : Layout P) (w : W) :
    (w.flatMap P).length ≤ w.length + ((P 1).length + (P 2).length) * arity w := by
  induction w with
  | nil => simp [arity]
  | cons i w ih =>
    have ha : arity (i::w) = arity [i] + arity w := arity_cat [i] w
    rw [ha,Nat.mul_add,List.flatMap_cons,List.length_append,List.length_cons]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · rw [h.copy,show arity [0] = 0 from rfl,Nat.mul_zero,List.length_cons,List.length_nil]; omega
    · rw [show arity [1] = 1 from rfl,Nat.mul_one]; omega
    · rw [show arity [2] = 1 from rfl,Nat.mul_one]; omega

theorem Layout.bounded (h : Layout P) (w : W) : Bounded P (w.flatMap P) := by
  let M := (P 1).length + (P 2).length
  let B := w.length + M * arity w + 1
  have bound (u : W) (e : arity u = arity w) (le : u.length ≤ B) (xs : List Bool) :
      (run P (u.flatMap P) xs).length ≤ B + M * arity w := by
    have hg : (u.flatMap P).length ≤ u.length + M * arity w := e ▸ h.growth u
    induction xs generalizing u with
    | nil => rw [run];omega
    | cons x xs ih =>
      rw [run,sweep_stripe]
      have he : arity (child P u x) = arity w := (h.arity_child _ _).trans e
      have ht := stripe_lengths (u.flatMap P)
      have hh : (child P u x).length ≤ B := by
        unfold child
        unfold B at *
        cases x <;> omega
      apply ih _ he hh
      rw [← he]
      exact h.growth _
  exact ⟨_,bound w rfl (by unfold B;omega)⟩

end ClockSpectra.EqualAffine
