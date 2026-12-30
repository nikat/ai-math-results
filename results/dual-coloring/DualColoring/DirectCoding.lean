import DualColoring.DirectTrial
import DualColoring.UniformProduct
import DualColoring.UniformLazy

/-!
# Encoding by field coordinates

The executable encoder and decoder descend two subtrees at a quadratic
extension. Their values agree with a search in the complete enumeration.
The number of charged scalar steps is linear in the bit width.
-/

namespace DualColoring.Direct.Fast
open Binary RAM.Word
open Uniform (Work tick)

class Coding (S : Supply) where
  put : S.carrier → Work Nat
  get : Nat → Work S.carrier
  encode : ∀ x, (put x).val = enc S x
  decode : ∀ i, (get i).val = RAM.Word.decode S i
  put_cost : ∀ x, (put x).cost + 16 ≤ 32*S.bits
  get_cost : ∀ i, (get i).cost + 16 ≤ 32*S.bits

namespace Coding

@[instance_reducible] def base : Coding start where
  put x := tick 8 (enc start x)
  get i := tick 8 (RAM.Word.decode start i)
  encode _ := rfl
  decode _ := rfl
  put_cost _ := by change 8 + 16 ≤ 32*1; decide
  get_cost _ := by change 8 + 16 ≤ 32*1; decide

variable (S : Supply) (C : Coding S)

def join (x : Quad S.param) : Work Nat := do
  let lo ← C.put x.lo
  let hi ← C.put x.hi
  tick 16 (address (2^S.bits) lo hi)

def split (i : Nat) : Work (Quad S.param) :=
  let q := 2^S.bits
  if i<q*q then do
    let lo ← C.get (i/q)
    let hi ← C.get (i%q)
    tick 16 ⟨lo,hi⟩
  else tick 16 0

theorem join_val (x : Quad S.param) : (join S C x).val = enc (Binary.extend S) x := by
  simp only [join,Uniform.bind_val,Uniform.tick_val,C.encode,Uniform.enc_pair,S.order]

theorem split_val (i : Nat) : (split S C i).val = RAM.Word.decode (Binary.extend S) i := by
  unfold split
  rw [← S.order]
  dsimp only
  split
  next h =>
    have lo := Nat.div_lt_of_lt_mul h
    have hi := Nat.mod_lt i (show 0 < S.values.length by
      rw [S.order]; exact Nat.pow_pos (by decide))
    have valid : i < (Binary.extend S).values.length := by rw [extend_length]; exact h
    apply enc_injective (Binary.extend S)
    rw [enc_decode (Binary.extend S) valid]
    simp only [Uniform.bind_val,Uniform.tick_val,C.decode,Uniform.enc_pair,
      enc_decode S lo,enc_decode S hi,address,Nat.mod_add_div]
  next h =>
    have le : (Binary.extend S).values.length ≤ i := by rw [extend_length]; omega
    rw [RAM.Word.decode,List.getElem?_eq_none le]
    rfl

theorem join_cost (x : Quad S.param) : (join S C x).cost + 16 ≤ 32*(Binary.extend S).bits := by
  simp only [join,Uniform.bind_cost,Uniform.tick_cost]
  have := C.put_cost x.lo
  have := C.put_cost x.hi
  change _ ≤ 32*(S.bits+S.bits)
  omega

theorem split_cost (i : Nat) : (split S C i).cost + 16 ≤ 32*(Binary.extend S).bits := by
  have a := C.get_cost (i/(2^S.bits))
  have b := C.get_cost (i%(2^S.bits))
  change _ ≤ 32*(S.bits+S.bits)
  unfold split
  dsimp only
  split <;> simp only [Uniform.bind_cost,Uniform.tick_cost] <;> omega

@[instance_reducible] def raise : Coding (Binary.extend S) :=
  ⟨join S C,split S C,join_val S C,split_val S C,join_cost S C,split_cost S C⟩

@[instance_reducible] def descend (target : Nat) : (fuel : Nat) → (S : Supply) → Coding S →
    Coding (ensure target fuel S)
  | 0, _, c => c
  | k+1, S, c => by
    rw [ensure]
    split
    · exact descend target k (Binary.extend S) (raise S c)
    exact c

instance trial (d : Nat) : Coding (fieldFor d) := by
  unfold fieldFor
  exact descend (alphabet d) (alphabet d) start base

end Coding

def fastLabel (d i : Nat) : (fieldFor d).carrier :=
  ((Coding.trial d).get i).val

theorem fastLabel_eq (d : Nat) : fastLabel d = label d := by
  funext i
  exact (Coding.trial d).decode i

theorem bits_le (d : Nat) : (fieldFor d).bits ≤ 2*width d := by
  have h := (field_bounds d).2
  rw [(fieldFor d).order,alphabet,← Nat.pow_mul,Nat.mul_comm (width d)] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h

end DualColoring.Direct.Fast
