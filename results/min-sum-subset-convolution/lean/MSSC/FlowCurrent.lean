import MSSC.FlowUpdate
import MSSC.FlowSeed
import MSSC.FlowMono

/-! Register 8 counts remaining updates. Register 9 is the current
prefix length. The last call at k = β leaves the two counts for the
existing normalization code. -/
namespace MSSC.RAM.Flow.Refine
open Copy

variable {n β k W : Nat} {f g : Table n} {m : Mem}

structure Current (β k : Nat) (f g : Table n) (m : Mem) : Prop where
  arrays : Arrays β f g m
  left : m 8 = ↑(β-k : Nat)
  level : m 9 = ↑k
  minima : Convolution (pref β k f) (pref β k g)
    (fun i => m (recordAddr n i.val))

structure Counts (W β k : Nat) (f g : Table n) (m : Mem) : Prop extends Current β k f g m where
  zero : ∀ i : Index n, 0 < m (recordAddr n i.val + 1) ↔
    Tag β k f g i (m (recordAddr n i.val)) 0
  one : ∀ i : Index n, 0 < m (recordAddr n i.val + 2) ↔
    Tag β k f g i (m (recordAddr n i.val)) 1
  nonneg : ∀ i : Index n, 0 ≤ m (recordAddr n i.val+1) ∧ 0 ≤ m (recordAddr n i.val+2)
  fits : ∀ i : Index n, Data W (m (recordAddr n i.val+1)) ∧ Data W (m (recordAddr n i.val+2))

theorem Counts.mono {V : Nat} (h : Counts W β k f g m) (le : W ≤ V) :
    Counts V β k f g m :=
  ⟨h.toCurrent,h.zero,h.one,h.nonneg,fun i => ⟨(h.fits i).1.mono le,(h.fits i).2.mono le⟩⟩

end MSSC.RAM.Flow.Refine
