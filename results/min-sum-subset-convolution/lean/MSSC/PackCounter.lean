import MSSC.PackSerial

/-! Counter on two adjacent registers. Both registers are read-only
in the loop body. The third register supplies the increment and the
unconditional backward branch. -/
namespace MSSC.Edition2
open RAM RAM.Flow

def tick (r : Nat) : Cmd :=
  .seq (.op (.literal (r+2) 1)) (.seq (.op (.sub r r (r+2)))
    (.seq (.op (.add (r+1) (r+1) (r+2))) (.op (.literal (r+2) 0))))

variable {r H W i z : Nat} {m : Mem}

theorem Data.smaller {p q : Nat} (fit : Data W p) (le : q ≤ p) : Data W q :=
  let reg : Addr (p+1) W p := ⟨Nat.le_refl _,fit⟩
  (reg.down le).data

theorem tick_run (top : Addr H W (r+2)) (fit : Data W (↑(i+z+1 : Nat)))
    (left : m r = ↑(z+1 : Nat)) (idx : m (r+1) = i) :
    ∃ t, Eval H W (tick r) m t 4 ∧ t r = z ∧ t (r+1) = ↑(i+1 : Nat) ∧ t (r+2) = 0 ∧
      ∀ j, j < r ∨ r+2 < j → t j = m j := by
  let a := write m (r+2) 1
  let b := write a r (↑z)
  let c := write b (r+1) (↑(i+1 : Nat))
  let d := write c (r+2) 0
  have one : Data W 1 := (top.down (show 1 ≤ r+2 by omega)).data
  have zero : Data W 0 := (top.down (show 0 ≤ r+2 by omega)).data
  have oneRun : Eval H W (.op (.literal (r+2) 1)) m a 1 := .op (.literal top one)
  have sub : Bin.sub.apply (a r) (a (r+2)) = z := by simp [Bin.apply,a,write,left]
  have add : Bin.add.apply (b (r+1)) (b (r+2)) = ↑(i+1 : Nat) := by
    simp [Bin.apply,b,a,write,idx]
  have ls := top.down (show r ≤ r+2 by omega)
  have ins := top.down (show r+1 ≤ r+2 by omega)
  have subRun : Eval H W (.op (.sub r r (r+2))) a b 1 := by
    unfold b
    rw [← sub]
    exact .op (.binary .sub ls ls top (by rw [sub]; exact Data.smaller fit (by omega)))
  have addRun : Eval H W (.op (.add (r+1) (r+1) (r+2))) b c 1 := by
    unfold c
    rw [← add]
    exact .op (.binary .add ins ins top (by rw [add]; exact Data.smaller fit (by omega)))
  have ret : Eval H W (.op (.literal (r+2) 0)) c d 1 := .op (.literal top zero)
  refine ⟨d,oneRun.seq (subRun.seq (addRun.seq ret)),?_,?_,write_same ..,?_⟩
  · simp [d,c,b,write]
  · simp [d,c,write]
  · intro j hj
    simp [d,c,b,a,write,show j ≠ r+2 by omega,show j ≠ r+1 by omega,show j ≠ r by omega]

end MSSC.Edition2
