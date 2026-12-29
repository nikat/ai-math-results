import Std

/-!
# Fixed-width unsigned arithmetic

The executable operations below take and return words. The natural numbers
in the value lemmas specify their behavior. The shift count is tested
before shifting, and the multiplication pretest uses unsigned division.
The all-ones word is obtained by modular negation of one. No wide product
or unbounded power instruction is required.
-/

namespace DualColoring.Uniform.Bounded

abbrev Word (w : Nat) := Fin (2^w)

namespace Word

variable {w : Nat}

/-- The all-ones constant. For zero bits there is just one word. -/
def limit (w : Nat) : Word w := -1

theorem one_val {w : Nat} (hw : 0 < w) : (1 : Word w).val = 1 := by
  change 1 % 2^w = 1
  exact Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) (by decide))

@[simp] theorem limit_val (w : Nat) : (limit w).val = 2^w-1 := by
  cases w with
  | zero => rfl
  | succ w =>
    have e := one_val (Nat.succ_pos w)
    have h : (1 : Word (w+1)) ≠ 0 := by
      intro he
      rw [he] at e
      contradiction
    rw [limit,Fin.val_neg,if_neg h,e]

/-- Encode an external natural by clipping at the largest word. -/
def ofNat (w n : Nat) : Word w :=
  ⟨min n (limit w).val, Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (limit w).isLt⟩

@[simp] theorem ofNat_val (w x : Nat) : (ofNat w x).val = min x (2^w-1) := by
  simp only [ofNat,limit_val]

theorem ofNat_val_of_le (w x : Nat) (h : x ≤ 2^w-1) : (ofNat w x).val = x :=
  (ofNat_val w x).trans (Nat.min_eq_left h)

@[simp] theorem ofNat_word_val (x : Word w) : ofNat w x.val = x :=
  Fin.ext (ofNat_val_of_le _ _ (by omega))

/-- The shift limit is itself representable at every width. -/
def bits (w : Nat) : Word w := ⟨w, Nat.lt_two_pow_self⟩

@[simp] theorem bits_val (w : Nat) : (bits w).val = w := rfl

def minus (x y : Word w) : Word w := if y ≤ x then x - y else 0
-- Totalize the primitives without executing division or log2 on zero.
def quot (x y : Word w) : Word w := if y = 0 then 0 else x / y
def rem (x y : Word w) : Word w := if y = 0 then x else x % y
def log (x : Word w) : Word w := if x = 0 then 0 else x.log2

@[simp] theorem minus_val (x y : Word w) : (minus x y).val = x.val - y.val := by
  unfold minus
  split
  · exact Fin.coe_sub_iff_le.mpr ‹_›
  · rename_i h
    rw [Fin.le_def] at h
    change 0 = x.val - y.val
    omega

@[simp] theorem quot_val (x y : Word w) : (quot x y).val = x.val / y.val := by
  unfold quot
  split
  · subst y
    simp
  · rfl

@[simp] theorem rem_val (x y : Word w) : (rem x y).val = x.val % y.val := by
  unfold rem
  split
  · subst y
    simp
  · rfl

@[simp] theorem log_val (x : Word w) : (log x).val = x.val.log2 := by
  unfold log
  split
  · subst x
    rfl
  · rfl

/-- Addition is performed only when there is enough headroom. -/
def satAdd (x y : Word w) : Word w :=
  if y ≤ minus (limit w) x then x + y else limit w

/-- Test before multiplying. The zero case avoids division by zero. -/
def satMul (x y : Word w) : Word w :=
  if y = 0 then 0 else if x ≤ quot (limit w) y then x * y else limit w

/-- Shift a single bit or saturate. No large exponent is evaluated. -/
def satPow (x : Word w) : Word w :=
  if x < bits w then (1 : Word w) <<< x else limit w

@[simp] theorem satAdd_val (x y : Word w) :
    (satAdd x y).val = min (x.val + y.val) (2^w-1) := by
  unfold satAdd
  simp only [Fin.le_def, minus_val, limit_val]
  split
  · rw [Fin.val_add, Nat.mod_eq_of_lt (by omega), Nat.min_eq_left (by omega)]
  · rw [limit_val, Nat.min_eq_right (by omega)]

@[simp] theorem satMul_val (x y : Word w) :
    (satMul x y).val = min (x.val * y.val) (2^w-1) := by
  unfold satMul
  by_cases h : y = 0
  · subst y
    simp
  have pos : 0 < y.val := Nat.pos_of_ne_zero (fun e => h (Fin.ext e))
  simp only [if_neg h, Fin.le_def, quot_val, limit_val, Nat.le_div_iff_mul_le pos]
  split
  · rw [Fin.val_mul, Nat.mod_eq_of_lt (by omega), Nat.min_eq_left (by omega)]
  · rw [limit_val, Nat.min_eq_right (by omega)]

@[simp] theorem satPow_val (x : Word w) :
    (satPow x).val = min (2^x.val) (2^w-1) := by
  unfold satPow
  simp only [Fin.lt_def, bits_val]
  split
  · next h =>
    have hpow := Nat.pow_lt_pow_right (a := 2) (by decide) h
    rw [Fin.shiftLeft_val, one_val (by omega), Nat.one_shiftLeft,
      Nat.mod_eq_of_lt hpow, Nat.min_eq_left (by omega)]
  · next h =>
    have hpow := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_lt h)
    rw [limit_val, Nat.min_eq_right (by omega)]

private theorem clip_mul (a b m : Nat) :
    min (min a m * b) m = min (a * b) m := by
  by_cases h : a ≤ m
  · rw [Nat.min_eq_left h]
  by_cases e : b = 0
  · simp [e]
  have hm : m ≤ a := Nat.le_of_not_le h
  have hb := Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero e)
  rw [Nat.min_eq_right hm, Nat.min_eq_right hb,
    Nat.min_eq_right (Nat.le_trans hb (Nat.mul_le_mul_right _ hm))]

/-- The recursion is over the fixed program literal d. Unrolling it
uses d guarded additions and d guarded products. -/
def cap (x : Word w) : Nat → Word w
  | 0 => 1
  | d+1 => satMul (cap x d) (satAdd x (ofNat w 2))

@[simp] theorem cap_val (x : Word w) (d : Nat) :
    (cap x d).val = min ((x.val+2)^d) (2^w-1) := by
  induction d with
  | zero =>
    rw [cap, Nat.pow_zero]
    cases w with
    | zero => rfl
    | succ w =>
      have h : 1 < 2^(w+1) := Nat.one_lt_pow (by omega) (by decide)
      rw [one_val (Nat.succ_pos _), Nat.min_eq_left (by omega)]
  | succ d ih =>
    have eb : (satAdd x (ofNat w 2)).val = min (x.val+2) (2^w-1) := by
      rw [satAdd_val, ofNat_val]
      omega
    rw [cap, satMul_val, ih, eb, clip_mul, Nat.mul_comm, clip_mul,
      Nat.mul_comm, Nat.pow_succ]

/-- A single word holds the exponential index and a polynomial factor. -/
def width (d n k : Nat) := k + d * (Nat.log2 (n+2) + 1) + 1

theorem width_bound (d n k : Nat) :
    (n+2)^d * 2^k ≤ 2^(width d n k)-1 := by
  have h : n+2 ≤ 2^((n+2).log2 + 1) := Nat.le_of_lt Nat.lt_log2_self
  have hpow := Nat.pow_le_pow_left h d
  have hle : (n+2)^d * 2^k ≤ 2^(k + d * ((n+2).log2 + 1)) := by
    rw [Nat.pow_add, Nat.mul_comm d, Nat.pow_mul, Nat.mul_comm (2^k)]
    exact Nat.mul_le_mul_right _ hpow
  have hlt : 2^(k + d * ((n+2).log2 + 1)) < 2^(width d n k) :=
    Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  omega

end Word
end DualColoring.Uniform.Bounded
