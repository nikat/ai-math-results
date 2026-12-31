import MSSC.FlowCountStep
import MSSC.FlowBegin
import MSSC.FlowAdvance

/-! Iterate a single uniform counting command, using the updated
minimum table as input to the next level. The last counts remain on
the tape for the existing decoder. -/
namespace MSSC.RAM.Flow.Refine

variable {c : Cmd} {T H W n β : Nat} {f g : Table n} {m : Mem}

def passes (c : Cmd) : Cmd := .loop 8 2 (.seq c advance)
def rounds (c : Cmd) : Cmd := .seq beginRounds (.seq (passes c) c)

theorem passes_eval (step : Step c T H W β f g)
    (high : 256*2^n ≤ H) (bits : n+4*β+14 ≤ W)
    (r k : Nat) (left : k+r = β) (curr : Current β k f g m) :
    ∃ t l, l ≤ r * (T + stepWork n) + 1 ∧ Eval H W (passes c) m t l ∧
      Current β β f g t := by
  have a₈ : Addr H W 8 := (end_addr n high (W:=W) (by omega)).down
    (by unfold recordAddr; omega)
  induction r generalizing k m with
  | zero =>
    have eq : k = β := by omega
    subst k
    exact ⟨m,1,by simp,.done a₈ (by rw [curr.left]; simp),curr⟩
  | succ r ih =>
    have hk : k < β := by omega
    obtain ⟨s,j,cost,ev,cnt⟩ := step k (by omega) m curr
    obtain ⟨u,l,le,sweepRun,next,z⟩ := advance_eval cnt hk high bits
    obtain ⟨t,p,bound,more,done⟩ := ih (k+1) (by omega) next
    have pos : 0 < m 8 := by rw [curr.left]; omega
    refine ⟨_,_,?_,.again a₈ pos (ev.seq sweepRun) (a₈.down (by decide))
      (by rw [z]; decide) more,done⟩
    rw [Nat.succ_mul]
    unfold stepWork at *
    omega

theorem rounds_eval (step : Step c T H W β f g) (hf : Bounded β f) (hg : Bounded β g)
    (arr : Copy.Arrays β f g m) (high : 256*2^n ≤ H) (bits : n+4*β+14 ≤ W) :
    ∃ t l, l ≤ stepWork n + (β * (T + stepWork n) + 1 + T) ∧
      Eval H W (rounds c) m t l ∧ Result β f g t := by
  obtain ⟨s,j,startCost,start,curr⟩ := begin_eval arr high bits
  obtain ⟨u,l,cost,ev,ready⟩ := passes_eval step high bits β 0 (by omega) curr
  obtain ⟨t,p,cap,last,cnt⟩ := step β (Nat.le_refl _) u ready
  exact ⟨_,_,Nat.add_le_add (by unfold stepWork; omega) (Nat.add_le_add cost cap),
    start.seq (ev.seq last),cnt.result hf hg⟩

end MSSC.RAM.Flow.Refine
