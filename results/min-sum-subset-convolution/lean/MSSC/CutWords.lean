import MSSC.Pipeline

/-!
Ternary words for the three disjoint classes of a cut. The coordinates
are numbered from the low bit of the masks. Colour 0 is the left operand,
1 the right operand, and 2 the complement of the requested output.
-/
namespace MSSC.Covering
open Mixed

abbrev Word (n : Nat) := Fin n → Fin 3
variable {n : Nat}

/-- Build a mask from its low-to-high bits. -/
def mask : {n : Nat} → (Fin n → Bool) → Index n
  | 0, _ => ⟨0, by decide⟩
  | n+1, bits =>
    let upper := mask (fun i : Fin n => bits i.succ)
    ⟨upper.val * 2 + (if bits 0 then 1 else 0), by
      have bound : upper.val < 2^n := upper.isLt
      rw [Nat.pow_succ]
      split <;> omega⟩

theorem mask_bit (bits : Fin n → Bool) (i : Fin n) :
    (mask bits).val.testBit i.val = bits i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [mask, Fin.val_zero, Nat.testBit_zero]
      cases h : bits 0 <;> simp <;> omega
    | succ j =>
      let upper := mask (fun i : Fin n => bits i.succ)
      change (upper.val * 2 + (if bits 0 then 1 else 0)).testBit j.val.succ = _
      rw [Nat.testBit_succ, show (upper.val * 2 + (if bits 0 then 1 else 0))/2 =
          upper.val by split <;> omega]
      exact ih _ j

theorem index_ext {a b : Index n}
    (h : ∀ i : Fin n, a.val.testBit i.val = b.val.testBit i.val) : a = b := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · exact h ⟨k,hk⟩
  · have le := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n ≤ k)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt le)]

/-- The output mask is the union of the two operand classes. -/
def decode (x : Word n) : Cut n :=
  (mask (fun i => decide (x i ≠ 2)), mask (fun i => decide (x i = 0)))

def encode (c : Cut n) : Word n :=
  fun i => if c.2.val.testBit i.val then 0 else if c.1.val.testBit i.val then 1 else 2

theorem legal_decode (x : Word n) : Legal (decode x) := by
  let s := (decode x).1
  let a := (decode x).2
  let b : Index n := ⟨a.val &&& s.val, Nat.and_lt_two_pow _ s.isLt⟩
  suffices b = a from congrArg Fin.val this
  apply index_ext
  intro i
  simp only [b, s, a, decode, Nat.testBit_and, mask_bit]
  by_cases z : x i = 0
  · simp [z]
  · simp [z]

theorem encode_decode (x : Word n) : encode (decode x) = x := by
  funext i
  simp only [encode, decode, mask_bit]
  split <;> try split
  all_goals simp_all <;> omega

theorem decode_encode {c : Cut n} (h : Legal c) : decode (encode c) = c := by
  have le (i : Fin n) : (c.2.val.testBit i.val && c.1.val.testBit i.val) =
      c.2.val.testBit i.val := by
    rw [← Nat.testBit_and, show c.2.val &&& c.1.val = c.2.val from h]
  apply Prod.ext <;> apply index_ext <;> intro i <;>
    simp only [decode, mask_bit] <;> rw [Bool.eq_iff_iff, decide_eq_true_eq] <;> unfold encode
  · specialize le i
    cases hx : c.2.val.testBit i.val <;> cases hy : c.1.val.testBit i.val <;>
      simp [hx,hy] at le ⊢
  · cases c.2.val.testBit i.val <;> cases c.1.val.testBit i.val <;> decide

private theorem sumBits (v : Fin 3) :
    (if decide (v ≠ 2) then 1 else 0 : Nat) =
    (if decide (v = 0) then 1 else 0 : Nat) + (if decide (v = 1) then 1 else 0 : Nat) := by
  revert v
  decide

theorem decode_add (x : Word n) :
    (decode x).1.val = (decode x).2.val + (mask (fun i => decide (x i = 1))).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    specialize ih (fun i => x i.succ)
    simp only [decode] at ih
    simp only [decode, mask]
    have h := sumBits (x 0)
    omega

/-- The right operand is exactly the colour-1 mask.
Thus replacing disjoint complementation by subtraction is sound. -/
theorem other_decode (x : Word n) :
    other (decode x).1 (decode x).2 = mask (fun i => decide (x i = 1)) := by
  apply Fin.ext
  unfold other
  simp only [decode_add, Nat.add_sub_cancel_left]

theorem encode_zero {c : Cut n} (h : Legal c) (i : Fin n) :
    encode c i = 0 ↔ c.2.val.testBit i.val = true := by
  rw [← decode_encode h, encode_decode]
  simp [decode, mask_bit]

theorem encode_one {c : Cut n} (h : Legal c) (i : Fin n) :
    encode c i = 1 ↔ (other c.1 c.2).val.testBit i.val = true := by
  rw [← decode_encode h, encode_decode, other_decode]
  simp [mask_bit]

theorem encode_two {c : Cut n} (h : Legal c) (i : Fin n) :
    encode c i = 2 ↔ c.1.val.testBit i.val = false := by
  rw [← decode_encode h, encode_decode]
  simp [decode, mask_bit]

end MSSC.Covering
