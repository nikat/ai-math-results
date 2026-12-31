import MSSC.FlowBank
import MSSC.FlowPack
import MSSC.FlowCosts

/-!
Free up to 31 static scratch cells before using indirect addressing.
Both variable-size input arrays are still recoverable, including when
a packed pair crosses a table boundary or lies beyond both inputs.
-/
namespace MSSC.RAM.Flow.Pack
variable {H W n β r : Nat} {f g : Table n}

def bank : Nat → Cmd
  | 0 => .skip
  | r+1 => .seq (bank r) (compress (slot r) (slot r+1))

theorem bank_eval (hf : Bounded β f) (hg : Bounded β g) (small : r ≤ 31)
    (high : 64+3*2^n ≤ H) (bits : n+2*β+10 ≤ W) :
    let m := (initial n β f g).mem
    ∃ k, k ≤ 12*r ∧ Eval H W (bank r) m (save m r) k := by
  let m := (initial n β f g).mem
  induction r with
  | zero => exact ⟨0,Nat.le_refl _,.skip _⟩
  | succ r ih =>
    obtain ⟨k,cap,h⟩ := ih (by omega)
    have a : Addr H W (slot r) := regs n β high (by omega) (by unfold slot; omega)
    have b : Addr H W (slot r+1) := regs n β high (by omega) (by unfold slot; omega)
    have keep₁ := save_outside m r (slot r) (Or.inr (Nat.le_refl _))
    have keep₂ := save_outside m r (slot r+1) (Or.inr (Nat.le_succ _))
    have hx : (save m r (slot r)).natAbs ≤ 2^β := by
      rw [keep₁]; exact initial_bound hf hg (by unfold slot; omega)
    have hy : (save m r (slot r+1)).natAbs ≤ 2^β := by
      rw [keep₂]; exact initial_bound hf hg (by unfold slot; omega)
    obtain ⟨l,cap',step⟩ := compress_eval a b (by omega) hx hy (by omega)
    rw [keep₁,keep₂] at step
    exact ⟨k+l,by omega,h.seq step⟩

theorem bank_run (hf : Bounded β f) (hg : Bounded β g) (small : r ≤ 31)
    {p : Program} (code : Contains p 0 ((bank r).emit 0)) :
    ∃ k, k ≤ 12*r ∧
      let t := run p (initial n β f g) k
      t.halted = false ∧ t.pc = (bank r).size ∧
      view r t.mem = (initial n β f g).mem ∧
      (∀ j, j < r → t.mem (slot j+1) = 0) ∧
      t.high ≤ 64+3*2^n ∧ t.width ≤ n+2*β+10 ∧
      t.elapsed ≤ 12*r*(n+2*β+10)^2 ∧ space t ≤ (64+3*2^n)*(n+2*β+10) := by
  obtain ⟨k,cap,ev⟩ := bank_eval hf hg small (Nat.le_refl _) (Nat.le_refl _)
  have ini := initial_at n β f g (H:=64+3*2^n) (W:=n+2*β+10) (by omega) (by omega)
  obtain ⟨fin,time,sp⟩ := ev.cost code ini
  refine ⟨k,cap,fin.live,?_,?_,?_,fin.high,fin.width,?_,sp⟩
  · rw [fin.pcEq,Nat.zero_add]
  · rw [fin.memEq,view_save]
  · intro j hj
    rw [fin.memEq]
    exact (save_pair _ hj).2
  · change _ ≤ 0+k*(n+2*β+10)^2 at time
    rw [Nat.zero_add] at time
    exact Nat.le_trans time (Nat.mul_le_mul_right _ cap)

end MSSC.RAM.Flow.Pack
