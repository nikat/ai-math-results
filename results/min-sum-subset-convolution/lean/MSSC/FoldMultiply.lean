import MSSC.FoldInputs
import MSSC.FoldFinish
import MSSC.CyclicCost

/-! Zero padding, followed by the scaled integer tensor power.
The accumulator array for the final scatter is reused as scratch. -/
namespace MSSC.RAM.Flow.FoldK
open MSSC.Cyclic MSSC.Kron SliceK

variable {r d Q a b c e H W R k w : Nat} {m t : Mem} {f g : Fin Q → Int}

def zeroPad (f : Fin Q → Int) (i : Nat) := if h : i < Q then f ⟨i,h⟩ else 0

private theorem bounded_pad (r d : Nat) (hf : ∀ i, (f i).natAbs ≤ 2^w) :
    BoundedTape (r^d) w (zeroPad f) := by
  intro i _
  unfold zeroPad
  split
  · exact hf _
  · simp

theorem volume_eq (r d : Nat) : volume r r (size r) (size r) d = (size r)^d := by
  simp [volume,Nat.max_eq_right (size_ge r)]

def multiplyCmd (r : Nat) := Cmd.seq pads (SliceK.contract (factor r))

def multiplyCost (r d Q : Nat) :=
  10*(r^d-Q)+12+cost r r (size r) (size r) d

theorem multiply_eval
    (free : Quartet H W a b c e R) (cap : (size r)^d ≤ R)
    (args : Inputs a b c e d m) (len : m 46 = Q) (width : m 47 = ↑(r^d : Nat))
    (radix : 0 < r) (fits : Q ≤ r^d)
    (hf : ∀ i, (f i).natAbs ≤ 2^w) (hg : ∀ i, (g i).natAbs ≤ 2^w)
    (src : ∀ i : Fin Q, m (a+i.val) = f i) (other : ∀ i : Fin Q, m (c+i.val) = g i)
    (bits : wordBound (factor r).widthConstant w d ≤ W) :
    ∃ t, Eval H W (multiplyCmd r) m t (multiplyCost r d Q) ∧
      (∀ z, t (a+(index z).val) = read (size r) d (transformed r d f g).1 z) ∧
      Kept a b c e R m t := by
  have room := Nat.le_trans (Nat.pow_le_pow_left (size_ge r) d) cap
  obtain ⟨u,prep,left,right,regs,kept⟩ := pads_eval free room args len width fits src other
  have large : 0 < size r := Nat.lt_of_lt_of_le radix (size_ge r)
  obtain ⟨t,run,out,fr⟩ := contract_eval (factor r) free (by rwa [volume_eq]) regs
    radix radix large (bounded_pad r d hf) (bounded_pad r d hg) left right bits
  refine ⟨t,prep.seq run,?_,fun j h away => (fr j h away).trans (kept j h away)⟩
  intro z
  rw [out _ (index z).isLt,contract_value,transformed,Factor.execute_contract,input,input,
    funext (read_columns r d (padded r d f)),funext (read_columns r d (padded r d g))]
  rfl

end MSSC.RAM.Flow.FoldK
