import MSSC.EmitProcess
import MSSC.EmitReset
import MSSC.OrderState

/-! One entry of the sorted array. The consumer may stream its
answers directly to the next stage. -/
namespace MSSC.RAM.Flow.OrderK
open List

variable {H W w a b c r i j N T : Nat} {m s t : Mem}
  {act : Cmd} {ds expected : List Report} {ps : List Int} {x y : Int}
  {R : Mem → List Report → Prop} {work : Nat → Prop}

variable {u : EmitState}

structure Stacked (m : Mem) (b W : Nat) (u : EmitState) : Prop where
  key : m 24 = u.lastKey
  ptr : m 25 = ↑(b+u.stack.length : Nat)
  len : m 26 = u.stack.length
  contents : Stack m b u.stack
  fit : ∀ p ∈ u.stack, Data W p

def handle (act : Cmd) := Cmd.seq reset (process act)

theorem handle_eval (v : Visitor act H W T b N work R expected)
    (h : R m u.output) (state : Stacked m b W u)
    (want : (emitStep u (i,y)).output <+: expected)
    (zero : m 2 = 0) (one : m 3 = 1) (key : m 13 = i) (val : m 14 = y) (base : m 33 = b)
    (order : u.lastKey ≤ i) (lo : 80 ≤ b) (last : Addr H W (b+N))
    (size : u.stack.length < N) (bound : i ≤ 2^w) (weight : Data W y) (bits : w+4 ≤ W) :
    ∃ t l, l ≤ (batchFor (current u (i,y)) (i,y)).length*(T+5)+11 ∧
      Eval H W (handle act) m t l ∧ R t (emitStep u (i,y)).output ∧
      Stacked t b W (emitStep u (i,y)) ∧
      (∀ j, j < 13 ∨ 17 < j ∧ j < 24 ∨ 26 < j → Away b N j → ¬work j → t j = m j) := by
  obtain ⟨s,l,time,ev,k,p,c,fr⟩ := reset_eval state.key state.ptr state.len base key zero order lo
    (last.down (by omega)) bound bits
  have same (j : Nat) (hj : j < 15 ∨ 17 < j ∧ j < 24 ∨ 26 < j) : s j = m j :=
    fr j (by omega) (by omega) (by omega) (by omega)
  let cur := current u (i,y)
  have old : Stack s b u.stack := stack_congr state.contents (fun j hj _ => same j (by omega))
  have curOk : Stack s b cur ∧ cur.length < N ∧ ∀ p ∈ cur, Data W p := by
    unfold cur current
    split
    · exact ⟨old,size,state.fit⟩
    · exact ⟨trivial,by simp; omega,by simp⟩
  have fresh := v.stable h (t:=s) (fun j hj _ => same j (by omega))
  obtain ⟨t,d,cost,run,out,tape,ptr,len,save⟩ := process_eval (i:=i) (ps:=cur) v fresh want
    ((same _ (by decide)).trans zero) ((same _ (by decide)).trans one) ((same _ (by decide)).trans val)
    p c curOk.1 lo last curOk.2.1 curOk.2.2 weight
  have now := (save 24 (by decide) (.inl (by omega)) (v.low (by decide))).trans k
  have fit : ∀ z ∈ after cur y, Data W z := by
    unfold after
    split
    · intro z hz
      rcases List.mem_cons.mp hz with eq|mem
      · exact eq.symm ▸ weight
      · exact curOk.2.2 z mem
    · exact curOk.2.2
  refine ⟨_,_,?_,ev.seq run,out,⟨now,?_,?_,?_,?_⟩,?_⟩
  · unfold cur at cost
    omega
  · simpa only [emitStep,after,cur,Nat.add_assoc] using ptr
  · exact len
  · exact tape
  · exact fit
  · intro j hj away nw
    exact (save j (by omega) away nw).trans (same j (by omega))

end MSSC.RAM.Flow.OrderK
