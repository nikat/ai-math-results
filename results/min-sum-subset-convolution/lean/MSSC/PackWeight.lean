import MSSC.PackGenerate

/-! Hamming weight of a variable-width mask and its RAM program. -/
namespace MSSC.Edition2
open Mask RAM.Flow.Butterfly

def nsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => nsum f k + f k

theorem nsum_cast (f : Nat → Nat) (i : Nat) :
    (↑(nsum f i) : Int) = tally (fun j => ↑(f j)) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [nsum,Int.natCast_add,ih,tally]

theorem nsum_congr {u v : Nat → Nat} {k : Nat} (eq : ∀ i, i < k → u i = v i) :
    nsum u k = nsum v k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [nsum,nsum,ih (fun i hi => eq i (by omega)),eq k (by omega)]

def ones (w a : Nat) := nsum (fun j => a/2^j%2) w

namespace Binary

def weight {w : Nat} (a : Addr w) := ones w (offset a)

theorem bit_eq (a b i : Nat) (eq : a.testBit i = b.testBit i) :
    a / 2^i % 2 = b / 2^i % 2 := by
  simp only [Nat.testBit_eq_decide_div_mod_eq] at eq
  by_cases h : a/2^i%2 = 1 <;> simp [h] at eq <;> omega

theorem weight_cons {w : Nat} (a : Addr w) (b : Bool) :
    weight (.cons b a) = weight a + b.toNat := by
  have top := high_bit b a
  rw [Nat.testBit_eq_decide_div_mod_eq] at top
  unfold weight ones
  rw [nsum]
  have eq : nsum (fun j => offset (.cons b a)/2^j%2) w =
      nsum (fun j => offset a/2^j%2) w :=
    nsum_congr fun i lt => bit_eq _ _ _ (low_bit _ _ lt)
  rw [eq]
  cases b <;> simp at top ⊢ <;> omega

theorem weight_le {w : Nat} (a : Addr w) : weight a ≤ w := by
  induction a with
  | nil => exact Nat.zero_le _
  | cons b a ih => rw [weight_cons]; cases b <;> simp <;> omega

theorem weight_zero (w : Nat) : weight (zeroAddr w) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => rw [zeroAddr,weight_cons,ih]; rfl

end Binary

variable {I : Type} {S : Scope I} {k v : I → Nat}

theorem Reads.sum {f : I → Nat → Nat} (count : Reads S k)
    (small : Poly S.n k) (body : Reads (S.pick k) (fun i => f i.1 i.2.val)) :
    Reads S (fun x => nsum (f x) (k x)) :=
  ((Read.tally (f:=fun x i => f x i) count body).read small).congr
    fun _ => (nsum_cast ..).symm

theorem Reads.ones (a : Reads S v) (width : Reads S k) (small : Poly S.n k) :
    Reads S (fun x => Edition2.ones (k x) (v x)) := by
  have ctx := View.pick S k
  have idx : Poly (S.pick k).n (fun i => i.2.val) :=
    (small.view ctx).le fun i => Nat.le_of_lt i.2.isLt
  exact width.sum (f:=fun x i => v x/2^i%2) small ((a.view ctx).bit width.index idx)

end MSSC.Edition2
