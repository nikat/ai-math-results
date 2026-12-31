import MSSC.FoldWidth
import MSSC.FoldCost
import MSSC.FlowCosts

/-! Time and space for a cyclic command inside any enclosing program.
The four buffers must be available at entry. The computation returns
live with all residue sums in the second buffer. -/
namespace MSSC.RAM.Flow.FoldK
open MSSC.Cyclic MSSC.Kron SliceK

variable {r d Q a b c e H W R k w : Nat} {m t : Mem} {f g : Fin Q → Int}

variable {n β u h j E : Nat}

def block (u Q : Nat) := (size (2^u))^depth u Q

theorem kernel_rate (pos : 0 < Q) (digit : 0 < u) (he : E ≤ n)
    (limit : Q ≤ (n+β+2)^j * 2^E) :
    kernelCost u Q (boundK n β j u) + 8*block u Q ≤
      (n+β+2)^workDegree j u * 2^(E+n/u) := by
  apply Nat.le_trans _ (product_rate pos digit he limit)
  unfold kernelCost boundK block
  omega

theorem linked_kernel {p : Program} {pc : Nat} {s : State}
    (code : Contains p pc ((kernel u).emit pc))
    (free : Quartet H W a b c e (block u Q))
    (start : At H W pc m s)
    (sa : m 26 = a) (sb : m 27 = b) (sc : m 28 = c) (se : m 30 = e)
    (len : m 46 = Q) (pos : 0 < Q) (digit : 0 < u)
    (hf : ∀ i, (f i).natAbs ≤ 2^w) (hg : ∀ i, (g i).natAbs ≤ 2^w)
    (src : ∀ i : Fin Q, m (a+i.val) = f i) (other : ∀ i : Fin Q, m (c+i.val) = g i)
    (he : E ≤ n) (limit : Q ≤ (n+β+2)^j * 2^E)
    (input : w ≤ (n+β+2)^h) (bits : (n+β+2)^widthDegree j u h ≤ W) :
    ∃ t l, let v := RAM.run p s l
           At H W (pc+(kernel u).size) t v ∧
           (∀ i : Fin Q, t (b+i.val) = Cyclic.convolution f g i) ∧
           (∀ i, reserved i → Clear a b c e (block u Q) i → t i = m i) ∧
           l + 8*block u Q ≤ (n+β+2)^workDegree j u * 2^(E+n/u) ∧
           v.elapsed ≤ s.elapsed + l*W^2 ∧ space v ≤ H*W := by
  obtain ⟨dim,fits⟩ := bounds (u:=u) he limit
  obtain ⟨t,l,cost,ev,out,fr⟩ := kernel_eval free (Nat.le_refl _) sa sb sc se len pos digit
    hf hg src other dim fits (Nat.le_trans (kernel_width pos fits input) bits)
  obtain ⟨atEnd,time,mem⟩ := ev.cost code start
  exact ⟨t,l,atEnd,out,fr,Nat.le_trans (Nat.add_le_add_right cost _)
    (kernel_rate pos digit he limit),time,mem⟩

end MSSC.RAM.Flow.FoldK
