import MSSC.FlowLoop

/-!
Counted iterations with an arbitrary invariant on memory. The exact
cost includes the entry test, a test and a back jump per iteration,
and every instruction in the body.
-/
namespace MSSC.RAM.Flow
variable {H W i back : Nat} {body : Cmd}

def iterations (cost : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n+1 => 1+cost n+1+iterations cost n

theorem iterations_fixed (c n : Nat) :
    iterations (fun _ => c) n = n*(c+2)+1 := by
  induction n with
  | zero => simp [iterations]
  | succ n ih =>
    rw [iterations,ih,Nat.succ_mul]
    omega

/-- The invariant at r denotes a state with r iterations left. -/
theorem loop_invariant (P : Nat → Mem → Prop) (cost : Nat → Nat)
    (reg : Addr H W i) (ret : Addr H W back)
    (stop : ∀ m, P 0 m → m i ≤ 0)
    (next : ∀ r m, P (r+1) m → 0 < m i ∧
      ∃ t, Eval H W body m t (cost r) ∧ t back ≤ 0 ∧ P r t)
    {n : Nat} {m : Mem} (start : P n m) :
    ∃ t, Eval H W (.loop i back body) m t (iterations cost n) ∧ P 0 t := by
  induction n generalizing m with
  | zero => exact ⟨m,.done reg (stop m start),start⟩
  | succ n ih =>
    obtain ⟨yes,t,step,ok,h⟩ := next n m start
    obtain ⟨u,more,finish⟩ := ih h
    exact ⟨u,.again reg yes step ret ok more,finish⟩

theorem loop_fixed (P : Nat → Mem → Prop) (c : Nat)
    (reg : Addr H W i) (ret : Addr H W back)
    (stop : ∀ m, P 0 m → m i ≤ 0)
    (next : ∀ r m, P (r+1) m → 0 < m i ∧
      ∃ t, Eval H W body m t c ∧ t back ≤ 0 ∧ P r t)
    {n : Nat} {m : Mem} (start : P n m) :
    ∃ t, Eval H W (.loop i back body) m t (n*(c+2)+1) ∧ P 0 t := by
  rw [← iterations_fixed]
  exact loop_invariant P (fun _ => c) reg ret stop next start

theorem loop_cost_le (cost : Nat → Nat) (c n : Nat) (h : ∀ i, i < n → cost i ≤ c) :
    iterations cost n ≤ n*(c+2)+1 := by
  induction n with
  | zero => simp [iterations]
  | succ n ih =>
    have small := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have last := h n (Nat.lt_succ_self _)
    rw [iterations,Nat.succ_mul]
    omega

end MSSC.RAM.Flow
