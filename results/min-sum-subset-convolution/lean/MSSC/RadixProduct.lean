import MSSC.RadixKey
import MSSC.RadixSum
import MSSC.ButterflyKernel

/-! One convolution with two packed inputs recovers both tag counts.
The exponent contains the subset cardinality and the scaled word.
The width depends exponentially on the prefix length k. -/
namespace MSSC.RAM.Flow.Radix
open Suffix Butterfly

variable {n β k H W : Nat} {f g : Table n} {m : Mem}

def payload (n k : Nat) := (2*n+1)*((n+1)*stride k)

def encoded (β k : Nat) (f : Table n) :=
  Cube.init n (fun a => radix n ^ key β k f a)

def products (β k : Nat) (f g : Table n) :=
  (encoded β k f).convolve (encoded β k g)

theorem encoded_small (β k : Nat) (f : Table n) :
    Small (payload n k) (encoded β k f) := by
  intro a
  rw [encoded,Cube.atMask_init,radix,←Int.pow_mul,Int.natAbs_pow]
  exact Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_left _ (Nat.le_of_lt (key_lt β k f a)))

theorem products_at (β k : Nat) (f g : Table n) (s : Mask.Addr n) :
    (products β k f g).atMask s =
    Mask.addressSum n fun a => Mask.addressSum n fun b =>
      if decide (s = union a b) then radix n ^ (key β k f a + key β k g b) else 0 := by
  simp only [products,Cube.convolve_eq,Cube.atMask_init,unionSum,encoded,decide_eq_true_eq,
    Int.pow_add]

theorem products_tag (cur : Scale.Scaled β k f g m) (s : Mask.Addr n)
    (b : Nat) (hb : b ≤ 1) :
    0 < digit n (target k s (m (recordAddr n (ix s).val)) b) ((products β k f g).atMask s) ↔
      Refine.Tag β k f g (ix s) (m (recordAddr n (ix s).val)) b := by
  rw [products_at]
  exact (digit_pair _ (fun a c => key β k f a + key β k g c)
    (fun a c => decide (s = union a c))).trans
    (by simp only [decide_eq_true_eq]; exact key_match cur s b hb)

end MSSC.RAM.Flow.Radix
