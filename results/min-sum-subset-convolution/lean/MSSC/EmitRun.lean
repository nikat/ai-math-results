import MSSC.EmitFold
import MSSC.EmitWrite

/-! Run the streaming join on a sorted array. The additional space
for the scanner is one stack cell per input entry. -/
namespace MSSC.RAM.Flow.OrderK
open List

variable {H W w a b c r i j N T : Nat} {m s t : Mem}
  {act : Cmd} {ds expected : List Report} {ps : List Int} {x y : Int}
  {R : Mem → List Report → Prop} {work : Nat → Prop}

variable {xs : List Entry}

def listPairs (act : Cmd) := Cmd.seq beginEmit (traverse act)

theorem listPairs_eval (v : Visitor act H W T b N work R (reports xs))
    (h : R m []) (sorted : xs.Pairwise emitOrder)
    (zero : m 2 = 0) (one : m 3 = 1) (base : m 33 = b) (src : m 20 = a)
    (size : m 22 = xs.length) (tape : Tape m a xs)
    (lo : 80 ≤ a) (hi : 80 ≤ b) (last : Addr H W (a+2*xs.length)) (far : Addr H W (b+N))
    (sep : ∀ j, a ≤ j → j < a+2*xs.length → Away b N j ∧ ¬work j)
    (total : xs.length ≤ N) (fit : Fit w xs) (bits : w+4 ≤ W) :
    ∃ t l, l ≤ 23*xs.length+4+pairCount xs*(T+5) ∧
      Eval H W (listPairs act) m t l ∧ R t (reports xs) ∧ Preserved work b N m t := by
  obtain ⟨s,ev,k,p,c,keep⟩ := beginEmit_eval zero base (far.down (by omega)) hi
  have fr (j : Nat) (hj : j < 24 ∨ 26 < j) := keep j (by omega) (by omega) (by omega)
  have same : Untouched b N m s := fun j hj _ => fr j (by omega)
  have state : Stacked s b W startEmit := ⟨k,p,c,trivial,by simp [startEmit]⟩
  obtain ⟨t,l,time,run,done,frame⟩ := traverse_eval v (v.stable h same) state emitted_start
    (fun _ _ => Nat.zero_le _) (by simp) sorted (emitted_sorted sorted).exact
    ((fr _ (by decide)).trans zero) ((fr _ (by decide)).trans one)
    ((fr _ (by decide)).trans base) ((fr _ (by decide)).trans src)
    ((fr _ (by decide)).trans size) (tape_congr tape (fun j hj _ => fr j (by omega)))
    lo hi last far sep (by simpa using total) fit bits
  rw [reports_length] at time
  exact ⟨_,_,by omega,ev.seq run,done,same.save.trans frame⟩

end MSSC.RAM.Flow.OrderK
