import SerialTag32.Transform
import SerialTag32.Resize

/-! Marker words for shrinking. The argument n of penult is HALF
the resulting bit length. The two markers are counted from the right. -/
namespace SerialTag32
namespace Shrink
open Ring Capacity

def blank (n : Nat) := List.replicate n false
def full (n : Nat) := List.replicate n true
def last (n : Nat) := blank (n-1) ++ [true]
def penult (n : Nat) := weave (last n) (blank n)
def both (n : Nat) := weave (last n) (last n)
def stripe (n : Nat) := weave (full n) (blank n)

@[simp] theorem blank_length (n : Nat) : (blank n).length = n := by simp [blank]
@[simp] theorem full_length (n : Nat) : (full n).length = n := by simp [full]
@[simp] theorem last_length {n : Nat} (h : 0 < n) : (last n).length = n := by
  simp [last]; omega
theorem penult_length {n : Nat} (h : 0 < n) : (penult n).length = 2*n := by
  rw [penult, weave_length _ _ (by simp [last_length h]), last_length h]
theorem both_length {n : Nat} (h : 0 < n) : (both n).length = 2*n := by
  rw [both, weave_length _ _ rfl, last_length h]
@[simp] theorem stripe_length (n : Nat) : (stripe n).length = 2*n := by
  simp [stripe, weave_length _ _ (by simp : (full n).length = (blank n).length)]

theorem diff_blank (n k t : Nat) : Signal.diff k (bitsOf (blank n)) t = false := by
  induction k generalizing t with
  | zero =>
    simp [Signal.diff,bitsOf,blank,List.getElem?_replicate]
    split <;> rfl
  | succ k ih => simp [Signal.diff, ih]

@[simp] theorem enc_blank (n : Nat) : encode (blank n) = blank n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : blank (n+1) = false :: blank n := by simp [blank,List.replicate_succ]
    rw [e, top_tail, ← e, diff_blank, ih]
    exact e.symm

theorem split_last (n : Nat) (b : Bool) :
    List.replicate (n+1) b = List.replicate n b ++ [b] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    conv => rhs; rw [List.replicate_succ]
    exact congrArg (b :: ·) ih

theorem blank_end {n : Nat} (h : 0 < n) : blank (n-1) ++ [false] = blank n := by
  cases n with
  | zero => contradiction
  | succ n => exact (split_last n false).symm

theorem enc_last {n : Nat} (h : 0 < n) : encode (last n) = full n := by
  have e := toggle_last (blank (n-1)) false true
  rw [blank_end h, enc_blank] at e
  exact e.symm.trans (by simp [toggled, blank, full])

theorem xor_zero (v : Bits) (n : Nat) (h : v.length = n) :
    xorBits v (blank n) = v ∧ xorBits (blank n) v = v := by
  subst n
  induction v with
  | nil => exact ⟨rfl,rfl⟩
  | cons x v ih =>
    simp [blank,List.replicate_succ,xorBits] at ih ⊢
    exact ih

theorem xor_full (v : Bits) (n : Nat) (h : v.length = n) :
    xorBits (full n) v = toggled true v := by
  subst n
  induction v with
  | nil => rfl
  | cons x v ih => simp [full,List.replicate_succ,xorBits,toggled] at ih ⊢; exact ih

theorem xor_same (v : Bits) : xorBits v v = blank v.length := by
  induction v with
  | nil => rfl
  | cons x v ih => simp [xorBits, blank, List.replicate_succ] at ih ⊢; exact ih

theorem enc_penult {n : Nat} (h : 0 < n) : encode (penult n) = stripe n := by
  rw [penult, interleaved _ _ (by simp [last_length h]), enc_last h, enc_blank,
    (xor_zero _ n (full_length n)).1]
  rfl

theorem enc_both {n : Nat} (h : 0 < n) :
    encode (both n) = weave (blank n) (full n) := by
  rw [both, interleaved _ _ rfl, enc_last h, xor_same, full_length]

theorem xor_weave (a b c d : Bits) (hab : a.length = b.length)
    (hcd : c.length = d.length) :
    xorBits (weave a b) (weave c d) = weave (xorBits a c) (xorBits b d) := by
  induction a generalizing b c d with
  | nil => cases b <;> simp_all [weave,xorBits]
  | cons x a ih =>
    cases b with
    | nil => simp at hab
    | cons y b =>
      cases c with
      | nil => cases d <;> simp_all [weave,xorBits]
      | cons z c =>
        cases d with
        | nil => simp at hcd
        | cons s d =>
          exact congrArg (fun t => (x ^^ z) :: (y ^^ s) :: t)
            (ih b c d (Nat.succ.inj hab) (Nat.succ.inj hcd))

end Shrink
end SerialTag32
