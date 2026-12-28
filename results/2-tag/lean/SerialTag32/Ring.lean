import SerialTag32.Difference

/-! Logical shift registers, with a proof of the read and write equations
for all positive power-of-two lengths. -/
namespace SerialTag32
namespace Ring
open Signal

def bitsOf (v : Bits) : Stream := fun i => v[i]?.getD false

def encode (v : Bits) := triangle (bitsOf v) 0 v.length

@[simp] theorem encode_length (v : Bits) : (encode v).length = v.length :=
  triangle_length _ _ _

theorem diff_time (f : Stream) (n t : Nat) :
    diff n f (t+1) = diff n (fun i => f (i+1)) t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp only [diff, ih]

theorem triangle_time (f : Stream) (n t : Nat) :
    triangle f (t+1) n = triangle (fun i => f (i+1)) t n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [triangle, triangle, diff_time, ih]

theorem top_tail (v : Bits) (x : Bool) :
    encode (x :: v) = diff v.length (bitsOf (x :: v)) 0 :: encode v := by
  unfold encode
  rw [List.length_cons, triangle, triangle_time]
  rfl

theorem last_diff (n : Nat) {f g : Stream} {t : Nat} {c : Bool}
    (pre : ∀ i, t ≤ i → i < t+n → f i = g i)
    (ending : f (t+n) = (g (t+n) ^^ c)) :
    diff n f t = (diff n g t ^^ c) := by
  induction n generalizing t with
  | zero => exact ending
  | succ n ih =>
    simp only [diff]
    rw [diff_congr n (f := f) (g := g) (t := t)
      (by intro; intro; intro; apply pre <;> omega)]
    rw [ih (t := t+1) (by intro; intro; intro; apply pre <;> omega)
      (by rw [show t+1+n = t+(n+1) by omega]; exact ending), Bool.xor_assoc]

/-- Complementing the physical register flips only the logical last bit. -/
theorem toggle_last (v : Bits) (a c : Bool) :
    toggled c (encode (v ++ [a])) = encode (v ++ [a ^^ c]) := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    rw [List.cons_append, List.cons_append, top_tail, top_tail]
    have h : diff (v.length+1) (bitsOf ((x::v) ++ [a ^^ c])) 0 =
        (diff (v.length+1) (bitsOf ((x::v) ++ [a])) 0 ^^ c) := by
      apply last_diff
      · intro i _ lt
        have l : i < (x::v).length := by simp; omega
        unfold bitsOf
        rw [List.getElem?_append_left l, List.getElem?_append_left l]
      · unfold bitsOf
        simp
    simp only [List.cons_append] at h
    simp only [List.length_append, List.length_cons, List.length_nil, h, toggled,
      List.map_cons, List.cons.injEq]
    exact ⟨trivial,ih⟩

def Size (v : Bits) := ∃ k : Nat, v.length = 2^k

theorem rotate (a : Bool) (v : Bits) (hs : Size (a::v)) :
    foldX false (encode (a::v)) = a ∧
    prefixes false (encode (a::v)) = encode (v ++ [a]) := by
  obtain ⟨k,hk⟩ := hs
  let w := a :: v
  let f := bitsOf (w ++ [a])
  have first : f 0 = a := rfl
  have last : f w.length = a := by simp [f,bitsOf]
  have enc : encode w = triangle f 0 w.length := by
    apply triangle_congr
    intro i _ hi
    simp only [f, bitsOf, List.getElem?_append_left (show i < w.length by omega)]
  have zero : diff w.length f 0 = false := by
    change w.length = 2^k at hk
    rw [hk, diff_power, Nat.zero_add, ← hk, first, last, Bool.xor_self]
  change foldX false (encode w) = a ∧ prefixes false (encode w) = _
  rw [enc, ← zero, triangle_end, Nat.zero_add, last, triangle_step, triangle_time]
  constructor
  · rfl
  · unfold encode
    rw [show (v ++ [a]).length = w.length by simp [w]]
    rfl

theorem fold_in (v : Bits) (p : Bool) : foldX p v = (p ^^ foldX false v) := by
  induction v generalizing p with
  | nil => simp [foldX]
  | cons i v ih =>
    rw [foldX, foldX, ih (p ^^ i), ih (false ^^ i), Bool.false_xor, Bool.xor_assoc]

theorem cumulative (v : Bits) (p : Bool) :
    prefixes p v = toggled p (prefixes false v) := by
  induction v generalizing p with
  | nil => rfl
  | cons i v ih =>
    rw [prefixes, prefixes, ih (p ^^ i), ih (false ^^ i)]
    simp [toggled, Function.comp_def, Bool.xor_comm p]

theorem compose (v : Bits) (p q : Bool) :
    toggled q (toggled p v) = toggled (p ^^ q) v := by
  simp [toggled, Function.comp_def]

theorem selected (v : Bits) (a p q : Bool) (hs : Size (a::v)) :
    replaceBank true p q (encode (a::v)) = encode (v ++ [a ^^ p ^^ (!q)]) := by
  simp only [replaceBank, ↓reduceIte]
  rw [cumulative, (rotate a v hs).2, toggle_last, toggle_last]

theorem passive (v : Bits) (a q : Bool) :
    replaceBank false false q (encode (v ++ [a])) = encode (v ++ [a ^^ q]) :=
  toggle_last v a q

def read : Nat → Bits → Bits
  | 0, _ => []
  | n+1, physical => foldX false physical :: read n (prefixes false physical)

theorem read_prefix (v rest : Bits) (hs : Size (v ++ rest)) :
    read v.length (encode (v ++ rest)) = v := by
  induction v generalizing rest with
  | nil => rfl
  | cons a v ih =>
    rw [List.length_cons, List.cons_append, read]
    rw [(rotate a (v ++ rest) hs).1, (rotate a (v ++ rest) hs).2, List.append_assoc, ih]
    unfold Size at *
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs

def decode (v : Bits) := read v.length v

theorem decode_encode (v : Bits) (hs : Size v) : decode (encode v) = v := by
  simpa [decode] using read_prefix v [] (by simpa using hs)

end Ring
end SerialTag32
