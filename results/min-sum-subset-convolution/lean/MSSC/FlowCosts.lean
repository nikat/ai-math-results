import MSSC.FlowLoop
import MSSC.Bridge

/-!
Transfer structured instruction counts to bit-time and high-water space
in the RAM semantics. The running width includes earlier instructions
in the surrounding program. The time bound is incremental.
-/
namespace MSSC.RAM.Flow

variable {p : Program} {H W pc k : Nat} {x : Cmd} {m t : Mem}

private theorem run_cost {s : State} (last : At H W pc t (run p s k)) :
    (run p s k).elapsed ≤ s.elapsed + k*W^2 ∧ space (run p s k) ≤ H*W :=
  ⟨Nat.le_trans (time_from_steps p s k) (Nat.add_le_add_left
      (Nat.mul_le_mul_left k (Nat.pow_le_pow_left last.width 2)) _),
    Nat.mul_le_mul last.high last.width⟩

/-- Execution returns live at the instruction following this fragment. -/
theorem Eval.cost (h : Eval H W x m t k) (code : Contains p pc (x.emit pc))
    {s : State} (start : At H W pc m s) :
    let u := run p s k
    At H W (pc+x.size) t u ∧ u.elapsed ≤ s.elapsed + k*W^2 ∧ space u ≤ H*W := by
  have last := h.moves code s start
  exact ⟨last,run_cost last⟩

theorem Eval.whole_cost (h : Eval H W x m t k) {s : State} (start : At H W 0 m s) :
    let u := run (x.emit 0) s k
    At H W (x.emit 0).length t u ∧ u.elapsed ≤ s.elapsed + k*W^2 ∧ space u ≤ H*W := by
  have last := h.standalone start
  exact ⟨last,run_cost last⟩

/-- One further step executes the default stop beyond the program.
The final charge is included and memory is unchanged. -/
theorem Eval.halted_cost (h : Eval H W x m t k) {s : State} (start : At H W 0 m s) :
    let u := run (x.emit 0) s (k+1)
    u.halted = true ∧ u.mem = t ∧ u.elapsed ≤ s.elapsed + (k+1)*W^2 ∧ space u ≤ H*W := by
  obtain ⟨last,time,mem⟩ := h.whole_cost start
  dsimp only
  rw [run, step, last.live, last.pcEq, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (Nat.le_refl _)]
  refine ⟨rfl,last.memEq,?_,mem⟩
  rw [Nat.succ_mul, ← Nat.add_assoc]
  exact Nat.add_le_add time (Nat.pow_le_pow_left last.width 2)

end MSSC.RAM.Flow
