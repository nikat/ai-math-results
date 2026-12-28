import SerialTag32.Blocks

/-!
# Clock and ring coordinates by finite differences over the two-element field

Using a natural time argument avoids negative indices. The expression
'triangle f t n' contains n physical bits, ordered left to right. For a
periodic signal of period n = 2^k its parity is f t and its prefix XOR
is triangle f (t+1) n. This also serves as a logical-to-physical ring map.
-/
namespace SerialTag32
namespace Signal

abbrev Stream := Nat → Bool
def Periodic (n : Nat) (f : Stream) : Prop := ∀ t, f (t+n) = f t

def diff : Nat → Stream → Stream
  | 0, f => f
  | n+1, f => fun t => diff n f t ^^ diff n f (t+1)

theorem add_order (m n : Nat) (f : Stream) :
    diff (m+n) f = diff m (diff n f) := by
  induction m with
  | zero => simp [diff]
  | succ m ih =>
    rw [Nat.succ_add]
    funext i
    simp only [diff, ih]

theorem diff_power (k : Nat) (f : Stream) (t : Nat) :
    diff (2^k) f t = (f t ^^ f (t+2^k)) := by
  induction k generalizing f t with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_two, add_order, ih, ih, ih, ← Nat.add_assoc]
    generalize f t = a
    generalize f (t+2^k) = b
    generalize f (t+2^k+2^k) = c
    cases a <;> cases b <;> cases c <;> rfl

theorem vanish {k : Nat} {f : Stream} (hp : Periodic (2^k) f) (t : Nat) :
    diff (2^k) f t = false := by
  rw [diff_power, hp, Bool.xor_self]

def triangle (f : Stream) (t : Nat) : Nat → Bits
  | 0 => []
  | n+1 => diff n f t :: triangle f (t+1) n

@[simp] theorem triangle_length (f : Stream) (t n : Nat) :
    (triangle f t n).length = n := by
  induction n generalizing t <;> simp [triangle, *]

theorem diagonal (f : Stream) (t n : Nat) :
    (diff (n+1) f t ^^ diff n f t) = diff n f (t+1) := by
  simp only [diff]
  cases diff n f t <;> cases diff n f (t+1) <;> rfl

theorem triangle_end (f : Stream) (t n : Nat) :
    foldX (diff n f t) (triangle f t n) = f (t+n) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [triangle, foldX, diagonal, ih, show t+1+n = t+(n+1) by omega]

theorem triangle_step (f : Stream) (t n : Nat) :
    prefixes (diff n f t) (triangle f t n) = triangle f (t+1) n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [triangle, prefixes, diagonal, ih]
    rfl

theorem head {k : Nat} {f : Stream} (hp : Periodic (2^k) f) (t : Nat) :
    foldX false (triangle f t (2^k)) = f t := by
  rw [← vanish hp t, triangle_end, hp]

theorem shift {k : Nat} {f : Stream} (hp : Periodic (2^k) f) (t : Nat) :
    prefixes false (triangle f t (2^k)) = triangle f (t+1) (2^k) := by
  rw [← vanish hp t, triangle_step]

/-- A difference only depends on the closed interval of that order. -/
theorem diff_congr (n : Nat) {f g : Stream} {t : Nat}
    (h : ∀ i, t ≤ i → i ≤ t+n → f i = g i) : diff n f t = diff n g t := by
  induction n generalizing t with
  | zero => exact h t (by omega) (by omega)
  | succ n ih =>
    simp only [diff]
    rw [ih (t := t) (by intro; intro; intro; apply h <;> omega),
        ih (t := t+1) (by intro; intro; intro; apply h <;> omega)]

theorem triangle_congr (n : Nat) {f g : Stream} {t : Nat}
    (h : ∀ i, t ≤ i → i < t+n → f i = g i) :
    triangle f t n = triangle g t n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [triangle, triangle]
    rw [diff_congr n (f := f) (g := g) (t := t) (by intro; intro; intro; apply h <;> omega),
        ih (t := t+1) (by intro; intro; intro; apply h <;> omega)]

end Signal
end SerialTag32
