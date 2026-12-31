import MSSC.FoldSetup
import MSSC.FoldProduct

/-! For a fixed digit width the RAM chooses the required tensor
power from the modulus. All four base addresses are supplied by
the caller. The second buffer receives the result. -/
namespace MSSC.RAM.Flow.FoldK
open MSSC.Cyclic MSSC.Kron SliceK

variable {r d Q a b c e H W R k w : Nat} {m t : Mem} {f g : Fin Q → Int}

variable {u : Nat}

def kernel (u : Nat) := Cmd.seq (setup u) (productCmd (2^u))

def kernelWidth (u Q k w : Nat) :=
  max (10*(k+1)*(k+1)+100) (productWidth (2^u) (depth u Q) k w)

def kernelCost (u Q k : Nat) :=
  20*k+50 + productCost (2^u) (depth u Q) Q

def reserved (j : Nat) := j < 2 ∨ (4 ≤ j ∧ j < 10) ∨ j = 46 ∨ 49 ≤ j

theorem kernel_eval
    (free : Quartet H W a b c e R) (cap : (size (2^u))^depth u Q ≤ R)
    (sa : m 26 = a) (sb : m 27 = b) (sc : m 28 = c) (se : m 30 = e)
    (len : m 46 = Q) (pos : 0 < Q) (digit : 0 < u)
    (hf : ∀ i, (f i).natAbs ≤ 2^w) (hg : ∀ i, (g i).natAbs ≤ 2^w)
    (src : ∀ i : Fin Q, m (a+i.val) = f i) (other : ∀ i : Fin Q, m (c+i.val) = g i)
    (dim : size (2^u) ≤ 2^k) (fits : Q ≤ 2^k) (bits : kernelWidth u Q k w ≤ W) :
    ∃ t l, l ≤ kernelCost u Q k ∧ Eval H W (kernel u) m t l ∧
      (∀ i : Fin Q, t (b+i.val) = Cyclic.convolution f g i) ∧
      (∀ j, reserved j → Clear a b c e R j → t j = m j) := by
  obtain ⟨width,budget⟩ := Nat.max_le.mp bits
  obtain ⟨x,l,le,init,z,o,dep,n,r,same⟩ :=
    setup_eval digit pos len fits dim (free.left.last.down (by have := free.left.src; omega)) width
  have args : Inputs a b c e (depth u Q) x :=
    ⟨z,o,(same 26 (by decide)).trans sa,(same 27 (by decide)).trans sb,
      (same 28 (by decide)).trans sc,(same 30 (by decide)).trans se,dep⟩
  obtain ⟨t,run,out,keep⟩ := product_eval free cap args ((same 46 (by decide)).trans len)
    n r pos (Nat.two_pow_pos u) (depth_fits digit Q) hf hg
    (fun i => (same _ (by have := free.left.src; omega)).trans (src i))
    (fun i => (same _ (by have := free.right.src; omega)).trans (other i)) dim fits budget
  refine ⟨_,_,Nat.add_le_add_right le _,init.seq run,out,?_⟩
  intro j hj safe
  unfold reserved at hj
  exact (keep _ (by omega) safe).trans (same _ (by omega))

end MSSC.RAM.Flow.FoldK
