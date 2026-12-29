import Std

/-! The all-input block model. Bit zero selects positions 0, 2, ... -/
namespace ClockSpectra

abbrev Mask := Nat → Bool
abbrev Table (α : Type) := α → List α
variable {α : Type}

def parity (w : List α) : Bool := decide (w.length % 2 = 1)

def sweep (P : Table α) (x : Bool) : List α → List α
  | [] => []
  | i :: w => if x then sweep P false w else P i ++ sweep P true w

def run (P : Table α) (w : List α) : List Bool → List α
  | [] => w
  | x :: xs => run P (sweep P x w) xs

def Bounded (P : Table α) (w : List α) : Prop :=
  ∃ B : Nat, ∀ xs : List Bool, (run P w xs).length ≤ B

def Translates (P : Table α) (w : List α) (m : Mask) : Prop :=
  ∀ xs : List Bool, parity (run P w xs) = m xs.length

def Realizes (P : Table α) (w : List α) (m : Mask) : Prop :=
  Bounded P w ∧ Translates P w m

def spectrum (P : Table α) (m : Mask) : Prop := ∃ w, Realizes P w m

def shift (m : Mask) : Mask := fun n => m (n+1)
def prepend (a : Bool) (m : Mask) : Mask
  | 0 => a
  | n+1 => m n
def zero : Mask := fun _ => false
def pulse : Mask := prepend true zero
def add (m k : Mask) : Mask := fun n => m n ^^ k n

inductive Label where
  | I | II | III | IV | V | VI | VII
  deriving DecidableEq, Repr

def space : Label → Mask → Prop
  | .I, m => ∀ n, m n = false
  | .II, m => ∀ n, m (n+1) = false
  | .III, m => ∀ n, m (n+2) = false
  | .IV, m => ∀ n, m (n+2) = m (n+1)
  | .V, m => ∀ n, m (n+3) = false
  | .VI, m => ∀ n, m (n+3) = m (n+2)
  | .VII, m => ∀ n, m (n+3) = m (n+1)

def HasClass (P : Table α) (c : Label) : Prop := ∀ m, spectrum P m ↔ space c m

end ClockSpectra
