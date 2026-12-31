import MSSC.FoldMultiply

/-! Exact signed cyclic convolution in the original RAM model,
including movement, multiplication, scatter, and division. -/
namespace MSSC.RAM.Flow.FoldK
open MSSC.Cyclic MSSC.Kron SliceK

variable {r d Q a b c e H W R k w : Nat} {m t : Mem} {f g : Fin Q → Int}

def productCmd (r : Nat) := Cmd.seq (multiplyCmd r) (finish r)

def productCost (r d Q : Nat) := multiplyCost r d Q + finishCost r d Q

def productWidth (r d k w : Nat) :=
  max (4*k*(d+1)+d+20) (exponent r d w + Cyclic.widthConstant r + d + 4)

theorem product_eval
    (free : Quartet H W a b c e R) (cap : (size r)^d ≤ R)
    (args : Inputs a b c e d m) (len : m 46 = Q)
    (width : m 47 = ↑(r^d : Nat)) (count : m 48 = ↑((size r)^d : Nat))
    (pos : 0 < Q) (radix : 0 < r) (fit : Q ≤ r^d)
    (hf : ∀ i, (f i).natAbs ≤ 2^w) (hg : ∀ i, (g i).natAbs ≤ 2^w)
    (src : ∀ i : Fin Q, m (a+i.val) = f i) (other : ∀ i : Fin Q, m (c+i.val) = g i)
    (dim : size r ≤ 2^k) (fits : Q ≤ 2^k) (bits : productWidth r d k w ≤ W) :
    ∃ t, Eval H W (productCmd r) m t (productCost r d Q) ∧
      (∀ i : Fin Q, t (b+i.val) = Cyclic.convolution f g i) ∧
      (∀ j, j < 10 ∨ 45 < j → Clear a b c e R j → t j = m j) := by
  have high := free.left.src
  have high' := free.left.dst
  have qc := Nat.le_trans fit (Nat.le_trans (Nat.pow_le_pow_left (size_ge r) _) cap)
  have sep := free.left.sep
  obtain ⟨address,data⟩ := Nat.max_le.mp bits
  have grows : (factor r).widthConstant ≤ Cyclic.widthConstant r := Nat.le_max_left ..
  have budget : wordBound (factor r).widthConstant w d ≤ W := by
    have le := Nat.mul_le_mul_right d grows
    unfold wordBound
    unfold exponent at data
    rw [Nat.mul_assoc 6]
    rw [Nat.mul_assoc 7] at data
    omega
  obtain ⟨u,first,raw,keep⟩ := multiply_eval free cap args len width radix fit hf hg src other budget
  have fixed (j : Nat) (hj : j < 10 ∨ 25 < j ∧ j ≠ 31 ∧ j ≠ 32) (lo : j < 64) :
      u j = m j := keep j hj (free.low lo)
  obtain ⟨z,o,sa,sb,_,_,digits⟩ := args
  obtain ⟨t,second,out,same⟩ :=
    finish_eval pos radix fit
      ((fixed 2 (by decide) (by decide)).trans z) ((fixed 3 (by decide) (by decide)).trans o)
      ((fixed 26 (by decide) (by decide)).trans sa) ((fixed 27 (by decide) (by decide)).trans sb)
      ((fixed 48 (by decide) (by decide)).trans count)
      ((fixed 29 (by decide) (by decide)).trans digits)
      ((fixed 46 (by decide) (by decide)).trans len)
      high high' (by omega) (free.left.last.down (by omega)) (free.left.far.down (by omega))
      dim fits address data hf hg raw
  refine ⟨_,first.seq second,out,?_⟩
  intro j hj clear
  have := clear.2.1
  exact (same j hj (by omega)).trans (keep j (by omega) clear)

end MSSC.RAM.Flow.FoldK
