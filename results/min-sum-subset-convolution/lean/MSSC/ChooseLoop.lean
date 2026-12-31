import MSSC.ChooseBranch
import MSSC.ChooseRows

/-! Decode the requested fixed-weight sublist into its sum. The
number of operations is linear in the number of free positions. -/
namespace MSSC.RAM.Flow.QuotaK
open Covering.Quota

variable {H W n a b r h q C S v w i j N : Nat} {m t : Mem}
  {xs ys : List Nat}

def decode := Cmd.loop 11 2 (.seq startStep branch)

theorem decode_eval (state : Cursor m a xs.length h q v) (read : Tape m a xs)
    (lt : q < ways xs.length h) (size : xs.length ≤ n)
    (fit : v+xs.sum ≤ 2^n) (bits : 2*n+4 ≤ W) (lo : 80 ≤ a) (last : Addr H W (a+xs.length)) :
    ∃ t l, l ≤ 16*xs.length+1 ∧ Eval H W decode m t l ∧
      t 18 = ↑(v+(select xs h q).sum : Nat) ∧ t 17 = ↑(a+xs.length : Nat) ∧ Preserve m t := by
  have reg := last.down (j:=11) (by omega)
  induction xs generalizing m a h q v with
  | nil =>
    exact ⟨_,1,by decide,.done reg (by rw [state.left]; simp),state.acc,state.ptr,fun _ _ => rfl⟩
  | cons w xs ih =>
    obtain ⟨item,tail⟩ := read
    rw [List.length_cons] at state lt size last ⊢
    rw [List.sum_cons] at fit
    obtain ⟨p,ev,cur,fr⟩ := startStep_eval state item lt size (by omega) bits lo
      (last.down (by omega))
    have regs := last.down (j:=79) (by omega)
    rw [select,show a+(xs.length+1)=a+1+xs.length by omega]
    by_cases off : q < ways xs.length h
    · rw [ite_eq_left off]
      obtain ⟨s,run,next,hold⟩ := skip_eval cur off size bits regs
      have keep := fr.trans hold
      obtain ⟨t,l,time,rest,out,ptr,save⟩ := ih next
        (tape_congr tail (fun j hj _ => keep j (by omega))) off (by omega) (by omega) (by omega)
        (last.down (by omega))
      exact ⟨_,_,by omega,.again reg (by rw [state.left]; omega) (ev.seq run)
        (reg.down (by decide)) (Int.le_of_eq next.zero) rest,out,ptr,keep.trans save⟩
    · rw [ite_eq_right off]
      cases h with
      | zero => simp only [ways_nil] at off lt; omega
      | succ h =>
        obtain ⟨s,run,next,hold⟩ := take_eval cur (Nat.le_of_not_gt off) lt size (by omega) bits regs
        have keep := fr.trans hold
        rw [ways_succ] at lt
        obtain ⟨t,l,time,rest,out,ptr,save⟩ := ih next
          (tape_congr tail (fun j hj _ => keep j (by omega))) (by omega) (by omega) (by omega)
          (by omega) (last.down (by omega))
        rw [List.sum_cons,←Nat.add_assoc]
        exact ⟨_,_,by omega,.again reg (by rw [state.left]; omega) (ev.seq run)
          (reg.down (by decide)) (Int.le_of_eq next.zero) rest,out,ptr,keep.trans save⟩

end MSSC.RAM.Flow.QuotaK
