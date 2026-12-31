import MSSC.ChooseBody
import MSSC.GatherState

/-! Generate just the requested interval of ranks, preserving the tape
of radices. In particular a zero radix produces no instructions in
the loop body, so no division by zero can be reached. -/
namespace MSSC.RAM.Flow.QuotaK
open Covering.Quota

variable {H W n a b r h q C S v w i j N : Nat} {m t : Mem}
  {xs ys : List Nat}

variable {ps : List Piece} {A B : Nat} {side : Bool}


def generate (side : Bool) := Cmd.loop 24 2 (body side)

theorem generate_eval (side : Bool) (h : StateAt m a b A B ps.length q r) (src : Input m a ps)
    (total : q+r ≤ volume ps) (size : width ps ≤ n) (sum : mass ps ≤ 2^n)
    (fst : A ≤ 2^n) (snd : B ≤ 2^n)
    (bits : 2*n+4 ≤ W) (lo : 80 ≤ a) (last : Addr H W (a+cells ps))
    (hi : 80 ≤ b) (far : Addr H W (b+2*r)) (sep : a+cells ps ≤ b ∨ b+2*r ≤ a) :
    ∃ t l, l ≤ r*(price ps+14)+1 ∧ Eval H W (generate side) m t l ∧
      t 23 = ↑(b+2*r : Nat) ∧
      OrderK.Tape t b ((List.range' q r).map fun u => label side A B (unrank ps u)) ∧
      Keeps b r m t := by
  have reg := last.down (j:=24) (by omega)
  induction r generalizing b q m with
  | zero =>
    exact ⟨m,1,by simp,.done reg (by rw [h.rem]; simp),by simpa using h.dst,
      by trivial,fun _ _ _ => rfl⟩
  | succ r ih =>
    obtain ⟨s,l,time,ev,next,x,y,save⟩ := body_eval side h src (by omega) size sum fst snd
      bits lo last hi far
    have tail : Input s a ps :=
      src.change (fun j hj top => save j (by unfold safe; omega) (by omega))
    obtain ⟨t,d,cost,run,dst,out,keep⟩ := ih next tail (by omega) (by omega)
      (far.down (by omega)) (by omega)
    refine ⟨_,_,?_,.again reg (by rw [h.rem]; omega) ev (reg.down (by decide))
      (Int.le_of_eq next.zero) run,?_,?_,?_⟩
    · rw [Nat.succ_mul]; omega
    · rw [show b+2*(r+1) = b+2+2*r by omega]; exact dst
    · rw [List.range'_succ,List.map_cons]
      exact ⟨(keep b (by unfold safe; omega) (by omega)).trans x,
        (keep (b+1) (by unfold safe; omega) (by omega)).trans y,out⟩
    · intro j hj away
      exact (keep j hj (by omega)).trans (save j hj (by omega))

theorem generate_all (side : Bool) (h : StateAt m a b A B ps.length 0 (volume ps))
    (src : Input m a ps) (size : width ps ≤ n) (sum : mass ps ≤ 2^n)
    (fst : A ≤ 2^n) (snd : B ≤ 2^n)
    (bits : 2*n+4 ≤ W) (lo : 80 ≤ a) (last : Addr H W (a+cells ps))
    (hi : 80 ≤ b) (far : Addr H W (b+2*volume ps))
    (sep : a+cells ps ≤ b ∨ b+2*volume ps ≤ a) :
    ∃ t l, l ≤ volume ps*(price ps+14)+1 ∧ Eval H W (generate side) m t l ∧
      t 23 = ↑(b+2*volume ps : Nat) ∧
      OrderK.Tape t b ((sumProducts ps).map (label side A B)) ∧
      Keeps b (volume ps) m t := by
  rw [← map_unrank,List.map_map,List.range_eq_range']
  exact generate_eval side h src (by omega) size sum fst snd bits lo last hi far sep

end MSSC.RAM.Flow.QuotaK
