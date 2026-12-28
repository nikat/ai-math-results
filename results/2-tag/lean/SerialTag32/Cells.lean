import SerialTag32.Pass

/-! Frames, first-pass alignment and the two branches of the first pass. -/
namespace SerialTag32
open Letter

inductive Cell where
  | clock (bit : Bool)
  | data (bit : Bool)
  deriving DecidableEq, Repr

inductive Item where
  | clock (bit : Bool)
  | selected (bit : Bool)
  | passive (bit : Bool)
  deriving DecidableEq, Repr

def seed : List Cell → Word
  | [] => []
  | .clock i :: cs => lP i :: E :: seed cs
  | .data i :: cs => lA i :: E :: seed cs

def body : List Cell → Word
  | [] => []
  | .clock false :: cs => wP false :: wP true :: body cs
  | .clock true :: cs => E :: wP false :: wP true :: body cs
  | .data i :: cs => a i :: b i :: body cs

def input (cs : List Cell) : Word := R :: X :: seed cs
def work (h : Bool) (cs : List Cell) : Word :=
  if h then T :: E :: body cs else R :: X :: body cs

def pairs : List Item → Word
  | [] => []
  | .clock i :: xs => sP i :: xP i :: pairs xs
  | .selected i :: xs => sA i :: xA i :: pairs xs
  | .passive i :: xs => sA i :: xB i :: pairs xs

def frame (xs : List Item) : Word := L :: X :: pairs xs

def unmark : List Item → List Cell
  | [] => []
  | .clock i :: xs => .clock i :: unmark xs
  | .selected i :: xs | .passive i :: xs => .data i :: unmark xs

/-- A clock bit changes alignment before its own pair is read. -/
def align : Bool → List Cell → List Item
  | _, [] => []
  | p, .clock i :: cs => .clock (p ^^ i) :: align (p ^^ i) cs
  | false, .data i :: cs => .selected i :: align false cs
  | true, .data i :: cs => .passive i :: align true cs

def clockEnd : Bool → List Cell → Bool
  | p, [] => p
  | p, .clock i :: cs => clockEnd (p ^^ i) cs
  | p, .data _ :: cs => clockEnd p cs

@[simp] theorem seed_even (cs : List Cell) (p : Bool) : parity p (seed cs) = p := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [parity, seed, ih]

theorem seed_clean (cs : List Cell) : clean (seed cs) := by
  induction cs with
  | nil => simp [clean, seed]
  | cons c cs ih => cases c <;> simp [seed, clean_cons, ih]

theorem seed_scan (cs : List Cell) : scan false (seed cs) = body cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c <;> rename_i i <;> cases i <;> simp [seed, scan, prod, body, ih]

theorem start (cs : List Cell) : Progress (input cs) (work false cs) := by
  have h := pairPass R X (seed cs) (by decide) (by decide) (seed_clean cs)
  rw [seed_even, seed_scan] at h
  exact h

theorem body_clean (cs : List Cell) : clean (body cs) := by
  induction cs with
  | nil => simp [clean, body]
  | cons c cs ih =>
    cases c <;> rename_i i <;> cases i <;> simp [body, clean_cons, ih]

theorem body_parity (cs : List Cell) (p : Bool) :
    parity p (body cs) = clockEnd p cs := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih =>
    cases c <;> rename_i i <;> cases i <;> cases p <;>
      simp [body, parity, clockEnd, ih]

theorem body_scan (cs : List Cell) (p : Bool) :
    scan p (body cs) = pairs (align p cs) := by
  induction cs generalizing p with
  | nil => cases p <;> rfl
  | cons c cs ih =>
    cases c <;> rename_i i <;> cases i <;> cases p <;>
      simp [body, scan, prod, pairs, align, ih]

@[simp] theorem pairs_length (xs : List Item) :
    (pairs xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [pairs, ih, Nat.mul_succ]

@[simp] theorem align_length (p : Bool) (cs : List Cell) :
    (align p cs).length = cs.length := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih => cases c <;> cases p <;> simp [align, ih]

theorem pairs_clean (xs : List Item) : clean (pairs xs) := by
  induction xs with
  | nil => simp [clean, pairs]
  | cons x xs ih => cases x <;> simp [pairs, clean_cons, ih]

@[simp] theorem pairs_even (xs : List Item) (p : Bool) : parity p (pairs xs) = p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [pairs, parity, ih]

theorem pairs_scan (xs : List Item) : scan false (pairs xs) = seed (unmark xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [pairs, scan, prod, ih, unmark, seed]

theorem idle (cs : List Cell) (hz : clockEnd false cs = false) :
    Progress (work false cs) (work false (unmark (align false cs))) := by
  have h := pairPass R X (body cs) (by decide) (by decide) (body_clean cs)
  rw [body_parity, hz, body_scan] at h
  have j := pairPass R X _ (by decide) (by decide) (pairs_clean (align false cs))
  rw [pairs_even, pairs_scan] at j
  exact (h.trans j).trans (start _)

theorem report (cs : List Cell) (hz : clockEnd false cs = false) :
    Progress (work true cs) (frame (align false cs)) := by
  have h := pairPass T E (body cs) (by decide) (by decide) (body_clean cs)
  rw [body_parity, hz, body_scan] at h
  exact h

theorem startActive (cs : List Cell) (bit : Bool) (ha : clockEnd false cs = true) :
    Progress (work bit cs) (X :: pairs (align false cs)) := by
  cases bit
  · have h := pairPass R X (body cs) (by decide) (by decide) (body_clean cs)
    rw [body_parity, ha, body_scan] at h
    exact h
  · have h := pairPass T E (body cs) (by decide) (by decide) (body_clean cs)
    rw [body_parity, ha, body_scan] at h
    exact h

end SerialTag32
