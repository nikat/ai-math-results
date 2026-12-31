import MSSC.FlowProgram

/-! Simulation in any surrounding program. No assumption on elapsed
time is needed. The operational semantics charges each step using the
actual largest width attained so far. -/
namespace MSSC.RAM.Flow
variable {p : Program} {H W pc k : Nat} {x : Cmd} {m t : Mem}

theorem Eval.moves (h : Eval H W x m t k) (code : Contains p pc (x.emit pc)) :
    Moves H W p pc m (pc+x.size) t k := by
  induction h generalizing pc with
  | skip => exact Moves.refl
  | op a => exact a.moves code
  | @seq x y m t u k l a b ihx ihy =>
    rw [Cmd.emit] at code
    have snd := code.right
    rw [Cmd.length] at snd
    rw [Cmd.size,← Nat.add_assoc]
    exact (ihx code.left).trans (ihy snd)
  | @thenPos i back x y m t k reg yes first ret ok ih =>
    rw [Cmd.emit] at code
    have h₁ := code.left.left.left
    have h₂ := code.left.left.right
    have h₃ := code.left.right
    simp only [List.length_append,List.length_cons,List.length_nil,
      Cmd.length,Nat.zero_add,← Nat.add_assoc] at h₂ h₃
    simp only [Cmd.size,← Nat.add_assoc]
    exact ((jump_fall reg yes h₁).trans (ih h₂)).trans (jump_taken ret ok h₃)
  | @elseNonpos i back x y m t k reg no second ih =>
    rw [Cmd.emit] at code
    have h₁ := code.left.left.left
    have h₂ := code.right
    simp only [List.length_append,List.length_cons,List.length_nil,
      Cmd.length,Nat.zero_add,← Nat.add_assoc] at h₂
    simp only [Cmd.size,← Nat.add_assoc]
    exact (jump_taken reg no h₁).trans (ih h₂)
  | @done i back body m reg no =>
    rw [Cmd.emit] at code
    simp only [Cmd.size,← Nat.add_assoc]
    exact jump_taken reg no code.left.left
  | @again i back body m t u k l reg yes first ret ok rest ih₁ ih₂ =>
    have hbody := code
    rw [Cmd.emit] at hbody
    have h₁ := hbody.left.left
    have h₂ := hbody.left.right
    have h₃ := hbody.right
    simp only [List.length_append,List.length_cons,List.length_nil,
      Cmd.length,Nat.zero_add,← Nat.add_assoc] at h₂ h₃
    exact (((jump_fall reg yes h₁).trans (ih₁ h₂)).trans (jump_taken ret ok h₃)).trans
      (ih₂ code)

theorem Eval.standalone (h : Eval H W x m t k) {s : State} (start : At H W 0 m s) :
    At H W (x.emit 0).length t (run (x.emit 0) s k) := by
  have code : Contains (x.emit 0) 0 (x.emit 0) := by
    intro i _
    rw [Nat.zero_add]
  rw [Cmd.length,← Nat.zero_add x.size]
  exact h.moves code s start

end MSSC.RAM.Flow
