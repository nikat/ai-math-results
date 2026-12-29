import ClockSpectra.Interleaving
import ClockSpectra.Streams

/-!
# An adder below a source with one copy in each stripe

Normalize the input to the lower token by XOR with a fixed bit. The
profile records physical block equations, so its conclusions hold even
if erasers appear between the productive letters. We will verify both
the positive and the negative branches of the reflection criterion.
-/
namespace ClockSpectra.Opposite
variable {α : Type}

def shifts (P : Table α) (Y : α) (n : Nat) := (List.replicate n Y).flatMap P

def block (P : Table α) (X Y : α) (i j : Nat) :=
  shifts P Y i ++ P X ++ shifts P Y j

def letters (l u : Bool → Nat) := l false + l true + u false + u true

structure Profile (P : Table α) (X Y E : α) (s : Bool) (l u : Bool → Nat) : Prop where
  cover : ∀ i, i = X ∨ i = Y ∨ i = E
  erase : P E = []
  odd : parity (P Y) = true
  lower : ∀ x, sweep P (s ^^ x) (P Y) = if x then P Y else []
  upper : ∀ x, sweep P (s ^^ x) (P X) = block P X Y (l x) (u x)
  size : letters l u + 2 ≤ (P X).length

def condition (r : Bool) (l u : Bool → Nat) : Prop :=
  l true + u false + r.toNat = l false + u true + 1

def ones : Mask := fun _ => true

variable {P : Table α} {X Y E : α} {s : Bool} {l u : Bool → Nat}

theorem shifts_add (P : Table α) (Y : α) (i j : Nat) :
    shifts P Y (i+j) = shifts P Y i ++ shifts P Y j := by
  induction i with
  | zero => simp [shifts]
  | succ i ih =>
    rw [Nat.succ_add]
    simp only [shifts,List.replicate_succ,List.flatMap_cons,List.append_assoc] at *
    rw [ih]

theorem shifts_succ (P : Table α) (Y : α) (i : Nat) :
    shifts P Y (i+1) = P Y ++ shifts P Y i := by
  simp [shifts,List.replicate_succ]

theorem Profile.parity_shifts (h : Profile P X Y E s l u) (i : Nat) :
    parity (shifts P Y i) = decide (i % 2 = 1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [shifts_succ, parity_append,h.odd,ih]
    apply Bool.eq_iff_iff.mpr
    simp
    omega

theorem Profile.shifts_step (h : Profile P X Y E s l u) (x : Bool) (i : Nat) :
    sweep P (s ^^ x) (shifts P Y i) = shifts P Y ((x.toNat + i)/2) := by
  induction i generalizing x with
  | zero => cases x <;> rfl
  | succ i ih =>
    rw [shifts_succ,sweep_append,h.odd,h.lower,Bool.xor_assoc,ih]
    cases x
    · simp [Nat.add_comm]
    · simp only [ite_true,Bool.true_xor,Bool.not_true,Bool.toNat_true,
        Bool.toNat_false]
      rw [show (1 + (i+1))/2 = (0+i)/2+1 by omega,shifts_succ]

theorem block_length (P : Table α) (X Y : α) (i j : Nat) :
    (block P X Y i j).length = (i+j)*(P Y).length + (P X).length := by
  have hs (k : Nat) : (shifts P Y k).length = k * (P Y).length := by
    induction k with
    | zero => simp [shifts]
    | succ k ih => rw [shifts_succ,List.length_append, ih, Nat.succ_mul, Nat.add_comm]
  simp only [block,List.length_append,hs,Nat.add_mul]
  omega

end ClockSpectra.Opposite
