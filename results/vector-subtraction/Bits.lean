import Std
namespace Grundy.Pack
set_option autoImplicit false
set_option maxHeartbeats 1500000

def low (n : Nat) := (1 <<< n : Nat) - 1
def seg (l r : Nat) := low r ^^^ low (min l r)
def sq (d : Nat) := d*d
def pos (d j x y : Nat) := x + y*d + j*sq d

theorem low_bit (n i : Nat) : (low n).testBit i = decide (i < n) := by
  rw [low,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]

theorem seg_bit (l r i : Nat) : (seg l r).testBit i = decide (l ≤ i ∧ i < r) := by
  simp only [seg,Nat.testBit_xor,low_bit]
  by_cases u : l ≤ i <;> by_cases v : i < r <;>
    simp [u,v,show (i < min l r) ↔ (¬l ≤ i ∧ i < r) by omega]

theorem chunk_lt {x d : Nat} (h : x < d) (j k : Nat) :
    (x+j*d < k*d) ↔ j < k := by
  constructor
  · intro lt
    exact Nat.lt_of_mul_lt_mul_right (by omega : j*d < k*d)
  · intro lt
    have m := Nat.mul_le_mul_right d (show j+1 ≤ k by omega)
    rw [Nat.succ_mul] at m
    omega

theorem inside {x y d : Nat} (hx : x < d) (hy : y < d) : x+y*d < sq d :=
  (chunk_lt hx y d).mpr hy

theorem chunk_seg {x d : Nat} (h : x < d) (j k l : Nat) :
    (seg (k*d) (l*d)).testBit (x+j*d) = decide (k ≤ j ∧ j < l) := by
  rw [seg_bit]
  have a := chunk_lt h j k
  have b := chunk_lt h j l
  exact decide_eq_decide.mpr (by omega)

def join (n a b : Nat) := (a &&& low n) ||| (b <<< n)
theorem join_left (n a b i : Nat) (h : i < n) :
    (join n a b).testBit i = a.testBit i := by
  simp [join,Nat.testBit_shiftLeft,low_bit,h,Nat.not_le_of_lt h]
theorem join_right (n a b i : Nat) (h : n ≤ i) :
    (join n a b).testBit i = b.testBit (i-n) := by
  simp [join,Nat.testBit_shiftLeft,low_bit,h,Nat.not_lt_of_le h]

-- Balanced concatenation keeps the depth of kernel reduction logarithmic.
def tile (w : Nat) (f : Nat → Nat) : Nat → Nat → Nat
  | 0, a => f a
  | k+1, a => join ((1 <<< k)*w) (tile w f k a) (tile w f k (a+(1 <<< k)))

theorem tile_bit (w : Nat) (f : Nat → Nat) (k a j x : Nat) (hx : x < w) (hj : j < 2^k) :
    (tile w f k a).testBit (x+j*w) = (f (a+j)).testBit x := by
  induction k generalizing a j with
  | zero =>
    rw [show j=0 by simp at hj; omega]
    simp [tile]
  | succ k ih =>
    rw [Nat.pow_succ] at hj
    rw [tile,Nat.one_shiftLeft]
    by_cases h : j < 2^k
    · rw [join_left _ _ _ _ ((chunk_lt hx j _).mpr h),ih _ _ h]
    · rw [join_right _ _ _ _ (by have := chunk_lt hx j (2^k); omega)]
      rw [show x+j*w-2^k*w=x+(j-2^k)*w by rw [Nat.sub_mul]; have := Nat.mul_le_mul_right w (Nat.le_of_not_gt h); omega,
          ih _ _ (by omega),show a+2^k+(j-2^k)=a+j by omega]

def copies (w a : Nat) : Nat → Nat
  | 0 => a
  | k+1 => let b := copies w a k
           join ((1 <<< k)*w) b b

theorem copies_bit (w a k j x : Nat) (hx : x < w) (hj : j < 2^k) :
    (copies w a k).testBit (x+j*w) = a.testBit x := by
  have e : ∀ n b, copies w a n = tile w (fun _ => a) n b := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ k ih => intro b; simp only [copies,tile,←ih]
  rw [e k 0,tile_bit _ _ _ _ _ _ hx hj]

theorem piece_bit (w a j k x : Nat) (hx : x < w) :
    ((a &&& low w) <<< (k*w)).testBit (x+j*w) = (decide (j=k) && a.testBit x) := by
  rw [Nat.testBit_shiftLeft,Nat.testBit_and,low_bit]
  by_cases e : j=k
  · subst k
    simp [hx]
  by_cases h : j < k
  · simp [(Nat.not_le_of_lt ((chunk_lt hx _ _).mpr h)),e]
  have m := Nat.mul_le_mul_right w (show k+1 ≤ j by omega)
  rw [Nat.succ_mul] at m
  simp [show ¬(x+j*w-k*w < w) by omega,e]

end Grundy.Pack
