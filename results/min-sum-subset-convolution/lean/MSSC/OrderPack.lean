import MSSC.OrderPackStep
import MSSC.OrderResidual

/-! Prepare all packed records without overwriting any unread triple. -/
namespace MSSC.RAM.Flow.OrderK

variable {H W w D r a b c j i k N Q L : Nat} {m t : Mem}

variable {xs : List Triple}

def packLoop := Cmd.loop 23 2 packBody

theorem packLoop_eval (pos : 0 < Q) (h : Cursor m Q a b xs.length) (read : Raw m a xs)
    (lo : 80 ≤ a) (hi : 80 ≤ b) (last : Addr H W (a+3*xs.length)) (far : Addr H W (b+2*xs.length))
    (sep : a+3*xs.length ≤ b ∨ b+2*xs.length ≤ a)
    (small : Small w xs) (fits : Q ≤ 2^k) (bits : w+k+4 ≤ W) :
    ∃ t, Eval H W packLoop m t (18*xs.length+1) ∧ Tape t b (xs.map (convert pos)) ∧
      (∀ j, spared j → j < b ∨ b+2*xs.length ≤ j → t j = m j) := by
  have reg := last.down (j:=23) (by omega)
  induction xs generalizing m a b with
  | nil =>
    exact ⟨m,.done reg (by rw [h.rem]; simp),by trivial,fun _ _ _ => rfl⟩
  | cons e xs ih =>
    obtain ⟨i,v,d⟩ := e
    obtain ⟨src,val,tag,rest⟩ := read
    rw [List.length_cons] at h last far sep ⊢
    obtain ⟨idx,bound,weight⟩ := small _ List.mem_cons_self
    obtain ⟨s,ev,state,out,pay,hold⟩ := packBody_eval pos h src val tag lo hi last far
      idx bound weight fits bits
    have fresh : Raw s (a+3) xs :=
      raw_congr rest (fun j hj top => hold j (by unfold spared; omega) (by omega) (by omega))
    obtain ⟨t,tail,tape,keep⟩ := ih state fresh (by omega) (by omega) (last.down (by omega))
      (far.down (by omega)) (by omega) (fun e he => small e (List.mem_cons_of_mem _ he))
    rw [show 18*(xs.length+1)+1 = 1+16+1+(18*xs.length+1) by omega]
    refine ⟨_,.again reg (by rw [h.rem]; omega) ev (reg.down (by decide))
      (Int.le_of_eq state.zero) tail,?_,?_⟩
    · exact ⟨(keep b (by unfold spared; omega) (by omega)).trans out,
        (keep (b+1) (by unfold spared; omega) (by omega)).trans pay,tape⟩
    · intro j hj away
      exact (keep j hj (by omega)).trans (hold j hj (by omega) (by omega))

end MSSC.RAM.Flow.OrderK
