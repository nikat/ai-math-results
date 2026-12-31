import MSSC.FlowScalePass

/-! End-to-end execution for a counting pass valid at the given input.
The same linked program handles zero dimensions and zero bit budgets. -/
namespace MSSC.RAM.Flow.Walk

def core (c : Cmd) : Cmd := .seq Copy.inputs (Refine.rounds (.seq Scale.route c))

def program (c : Cmd) : Program := linked ((core c).emit 0)

def runBound (n β T : Nat) : Nat :=
  Copy.inputBound n β +
    (Refine.stepWork n + (β * (Scale.routeBound n β + T + Refine.stepWork n) +
      1 + (Scale.routeBound n β + T))) + tailSteps n β

theorem run_pass {n β T H W : Nat} {c : Cmd} {f g : Table n}
    (pass : Scale.Pass c T H W β f g) (hf : Bounded β f) (hg : Bounded β g)
    (high : 256*2^n ≤ H) (bits : n+4*β+14 ≤ W) :
    ∃ k, let t := run (program c) (initial n β f g) k
         k ≤ runBound n β T ∧ t.halted = true ∧ Convolution f g (output n t) ∧
           t.elapsed ≤ k*W^2 ∧ t.high ≤ H ∧ t.width ≤ W ∧ space t ≤ H*W := by
  obtain ⟨s,j,cost,load,arr⟩ := Copy.inputs_eval hf hg high bits
  have step := Scale.step_of_pass pass hf hg high bits
  obtain ⟨u,l,bound,rounds,result⟩ := Refine.rounds_eval step hf hg arr high bits
  have ev : Eval H W (core c) (initial n β f g).mem u (j+l) := load.seq rounds
  have pos := Nat.two_pow_pos n
  obtain ⟨ready,w,h⟩ := ev.atCounts (by omega) (by omega) result
  obtain ⟨halt,answer,_,peak,width⟩ := ready.finish hf hg
  let k := j+l+tailSteps n β
  let t := run (program c) (initial n β f g) k
  have time : k ≤ runBound n β T :=
    Nat.add_le_add_right (Nat.add_le_add cost bound) _
  have mem : t.high ≤ H := Nat.le_trans (Nat.le_of_eq peak) (Nat.max_le.mpr ⟨h,by unfold reserveEnd; omega⟩)
  have bits' : t.width ≤ W := Nat.le_trans (Nat.le_of_eq width) w
  refine ⟨k,time,halt,answer,?_,mem,bits',Nat.mul_le_mul mem bits'⟩
  have elapsed : t.elapsed ≤ 0 + k*t.width^2 :=
    time_from_steps (program c) (initial n β f g) k
  rw [Nat.zero_add] at elapsed
  exact Nat.le_trans elapsed (Nat.mul_le_mul_left k (Nat.pow_le_pow_left bits' 2))

end MSSC.RAM.Flow.Walk
