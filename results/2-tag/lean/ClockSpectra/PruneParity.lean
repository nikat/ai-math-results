import ClockSpectra.PruneEven

/-!
# Global parity obstruction

For a translating word the bit sum of the lengths over a positive-depth
input tree vanishes. Each such functional is a power of the incidence
matrix applied to the all-ones column, computed over the field of two
elements. A linear certificate for the all-ones column excludes every
nonzero mask. This criterion also applies after pruning.
-/

namespace ClockSpectra.Prune
variable {α : Type} {P : Table α} {w : List α} {m : Mask} {n : Nat}

def bitSum (q : α → Bool) : List α → Bool
  | [] => false
  | i :: w => q i ^^ bitSum q w

theorem bitSum_append (q : α → Bool) (u v : List α) :
    bitSum q (u ++ v) = (bitSum q u ^^ bitSum q v) := by
  induction u with
  | nil => simp [bitSum]
  | cons i w ih => simp only [List.cons_append, bitSum, ih, Bool.xor_assoc]

def column (P : Table α) : Nat → α → Bool
  | 0, _ => true
  | t+1, i => bitSum (column P t) (P i)

theorem column_zero (P : Table α) (w : List α) :
    bitSum (column P 0) w = parity w := by
  induction w <;> simp_all [bitSum,column]

theorem column_split (P : Table α) (k : Nat) (w : List α) :
    bitSum (column P (k+1)) w =
      (bitSum (column P k) (sweep P false w) ^^ bitSum (column P k) (sweep P true w)) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [sweep, Bool.false_eq_true, ite_false, ite_true, bitSum,bitSum_append]
    rw [ih]
    change (bitSum (column P k) (P i) ^^ _) = _
    exact (by decide : ∀ a b c : Bool, (a ^^ (b ^^ c)) = ((a ^^ c) ^^ b)) _ _ _

theorem column_vanish (hw : Realizes P w m) (k : Nat) :
    bitSum (column P (k+1)) w = false := by
  induction k generalizing w m with
  | zero =>
    have eq (x : Bool) : parity (sweep P x w) = m 1 := hw.2 [x]
    rw [column_split,column_zero,column_zero,eq,eq,Bool.xor_self]
  | succ k ih =>
    rw [column_split,ih (realizes_step hw false),ih (realizes_step hw true)]
    rfl

/-- Index k encodes the column of depth k+1. -/
def combination (P : Table α) (ks : List Nat) (i : α) : Bool :=
  bitSum (fun k => column P (k+1) i) ks

theorem combination_cons (P : Table α) (k : Nat) (ks : List Nat) (w : List α) :
    bitSum (combination P (k::ks)) w =
      (bitSum (column P (k+1)) w ^^ bitSum (combination P ks) w) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [bitSum,ih]
    change ((column P (k+1) i ^^ combination P ks i) ^^ _) = _
    exact (by decide : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) =
      ((a ^^ c) ^^ (b ^^ d))) _ _ _ _

theorem combination_vanish (hw : Realizes P w m) (ks : List Nat) :
    bitSum (combination P ks) w = false := by
  induction ks with
  | nil =>
    clear hw
    induction w <;> simp_all [bitSum,combination]
  | cons k ks ih => rw [combination_cons,column_vanish hw,ih]; rfl

theorem parity_blocked {ks : List Nat}
    (h : ∀ i, Bounded P [i] → combination P ks i = true) :
    HasClass P .I := by
  have eq (u : List α) (hu : Bounded P u) :
      bitSum (combination P ks) u = parity u := by
    induction u with
    | nil => rfl
    | cons i u ih =>
      have hi := bounded_letters.mp hu
      have hj : Bounded P u := bounded_letters.mpr (fun j hj => hi _ (by simp [hj]))
      simp [bitSum,h i (hi _ (by simp)),ih hj]
  intro m
  constructor
  · intro hm t
    obtain ⟨u,hu⟩ := spectrum_drop hm t
    have h0 := combination_vanish hu ks
    rw [eq u hu.1] at h0
    exact (show parity u = m t from hu.2 []).symm.trans h0
  · intro hm
    rw [show m = zero from funext hm]
    exact spectrum_zero P

def parityTest (P : Table (Fin n)) : Bool :=
  (subsets (List.range n)).any fun ks => (letters n).all (combination P ks)

theorem parityTest_sound {P : Table (Fin n)} (h : parityTest P = true) :
    HasClass P .I := by
  obtain ⟨ks,_,hs⟩ := List.any_eq_true.mp h
  exact parity_blocked (ks := ks) (fun i _ => List.all_eq_true.mp hs _ (mem_letters i))

end ClockSpectra.Prune
