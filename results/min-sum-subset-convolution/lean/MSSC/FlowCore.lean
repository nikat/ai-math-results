import MSSC.FlowLoop
import MSSC.Positive

/-! A structured program ending with the original count tape can be
linked to the existing boundary dispatch, normalization and decoder.
All bounds below use the same exponents as PositiveCore. -/
namespace MSSC.RAM.Flow

variable {n β k H W : Nat} {f g : Table n} {x : Cmd} {m : Mem}

structure Result (β : Nat) (f g : Table n) (m : Mem) : Prop where
  size : m 0 = n
  bits : m 1 = β
  tape : ∀ s : State, s.mem = m → CountTape s β f g

theorem Eval.atCounts (h : Eval H W x (initial n β f g).mem m k)
    (high : 2+3*2^n ≤ H) (width : n+β+10 ≤ W) (r : Result β f g m) :
    let s := run (x.emit 0) (initial n β f g) k
    AtCounts (x.emit 0) β f g k ∧ s.width ≤ W ∧ s.high ≤ H := by
  have start : At H W 0 (initial n β f g).mem (initial n β f g) :=
    ⟨rfl,rfl,rfl,high,width⟩
  have endState := h.standalone start
  refine ⟨⟨endState.pcEq,endState.live,?_,?_,r.tape _ endState.memEq⟩,
    endState.width,endState.high⟩
  · rw [endState.memEq]; exact r.size
  · rw [endState.memEq]; exact r.bits

theorem positive_of_eval (x : Cmd) (d w : Nat) (e : Nat → Nat)
    (he : Schedule.Sublinear e)
    (works : ∀ n β : Nat, 0 < n → 0 < β → ∀ f g : Table n, Bounded β f → Bounded β g →
      ∃ (k H W : Nat) (m : Mem), 2+3*2^n ≤ H ∧ n+β+10 ≤ W ∧
        Eval H W x (initial n β f g).mem m k ∧ Result β f g m ∧
        W ≤ (n+β+2)^w ∧
        k ≤ (n+β+2)^d * 2^(1484513816*n/1000000000 + e n) ∧
        H ≤ (n+β+2)^d * 2^(1371616630*n/1000000000 + e n)) :
    PositiveCore := by
  refine ⟨x.emit 0,d,w,e,he,?_⟩
  intro n β hn hb f g hf hg
  obtain ⟨k,H,W,m,high,width,ev,ready,wcap,time,space⟩ := works n β hn hb f g hf hg
  obtain ⟨tape,bits,mem⟩ := ev.atCounts high width ready
  exact ⟨k,tape,Nat.le_trans bits wcap,time,Nat.le_trans mem space⟩

end MSSC.RAM.Flow
