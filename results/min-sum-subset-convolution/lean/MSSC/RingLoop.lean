import MSSC.RingAdvance
import MSSC.RingCost

/-! A loop over all rank words reuses the same cyclic workspace. -/
namespace MSSC.RAM.Flow.RingK
open SliceK FoldK

variable {H W a b c d x y z v R V N Q i r k w u n : Nat} {m t : Mem}

variable {f g : Nat → Int}

def evaluateRows (u : Nat) := Cmd.loop 71 2 (step u)

theorem loop_eval (room : Scratch H W x y z v V) (layout : Panel H W a b c R (v+2*V))
    (cap : Q*N ≤ R) (space : block u Q ≤ V) (pos : 0 < Q) (digit : 0 < u) (rows : 0 < N)
    (hf : BoundedTape (Q*N) w f) (hg : BoundedTape (Q*N) w g)
    (dim : Cyclic.size (2^u) ≤ 2^k) (fits : Q ≤ 2^k) (bits : rowWidth u Q k w ≤ W)
    (sum : i+r = N) (h : Progress a b c x y z v Q N i r f g m) :
    ∃ t l, l ≤ loopCost u Q k r ∧ Eval H W (evaluateRows u) m t l ∧
      Tape b (Q*N) (inter Q N f g) t ∧ Stable x v V b (Q*N) m t := by
  have reg := room.regs.down (j:=71) (by decide)
  induction r generalizing i m with
  | zero =>
    rw [Nat.add_zero] at sum
    subst i
    exact ⟨_,1,by simp [loopCost],.done reg (by rw [h.rem]; decide),h.final rows,
      fun _ _ _ _ => rfl⟩
  | succ r ih =>
    obtain ⟨s,steps,cost,body,zero,next,frame⟩ :=
      step_eval room layout cap space pos digit hf hg dim fits bits sum h
    obtain ⟨t,l,budget,tail,out,save⟩ := ih (i:=i+1) (by omega) next
    refine ⟨_,_,?_,.again reg (by rw [h.rem]; omega) body (reg.down (by decide))
      (Int.le_of_eq zero) tail,out,fun j hj away other =>
        (save j hj away other).trans (frame j hj away other)⟩
    unfold loopCost at *
    rw [Nat.succ_mul]
    omega

end MSSC.RAM.Flow.RingK
