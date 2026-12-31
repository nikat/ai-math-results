import MSSC.CollectStep

/-! Every destination receives the sum of all requests addressed to
it. The list may interleave different splits and repeat destinations. -/
namespace MSSC.RAM.Flow.CollectK
open Covering Covering.Bundle

variable {H W V a b n r : Nat} {m t : Mem}

variable {xs : List Request} {pos : 0 < V}

def command := Cmd.loop 25 2 step

theorem command_eval (zero : m 2 = 0) (one : m 3 = 1)
    (ptr : m 24 = a) (rem : m 25 = xs.length)
    (base : m 29 = b) (mod : m 46 = V) (rd : ∀ e ∈ xs, Ready H W b pos m e)
    (input : QuotaK.Tape m a (tape xs)) (lo : 80 ≤ a) (last : Addr H W (a+4*xs.length))
    (apart : Apart a b pos xs) (fits : Enough W m xs) :
    ∃ t, Eval H W command m t (23*xs.length+1) ∧
      t 24 = ↑(a+4*xs.length : Nat) ∧ t 25 = 0 ∧
      (∀ j, safe j → t j = m j + ↑(owed xs j)) := by
  have reg := last.down (j:=25) (by omega)
  induction xs generalizing m a with
  | nil =>
    exact ⟨m,.done reg (by simp [rem]),by simpa using ptr,by simpa using rem,
      fun _ _ => by simp [owed]⟩
  | cons e xs ih =>
    rw [List.length_cons] at rem last ⊢
    have endAt := last.down (j:=a+4+4*xs.length) (by omega)
    have h := rd e List.mem_cons_self
    obtain ⟨v,acc,bound⟩ := fits e List.mem_cons_self
    rw [owed_cons,ite_eq_left rfl,← Nat.add_assoc] at bound
    obtain ⟨head,tail⟩ := (ShiftK.tape_append_iff e.words (tape xs)).mp input
    obtain ⟨s,run,next,len,delta⟩ := step_eval one ptr rem base mod h head lo
      (last.down (by omega)) (last.down (by omega)) acc (ScoreK.data_le bound (Nat.le_add_right ..))
    have stays (j : Nat) (hj : safe j) (ne : j ≠ e.dst) : s j = m j := by
      rw [delta j hj,ite_eq_right ne,Int.natCast_zero,Int.add_zero]
    have low := h.high
    have fixed (j : Nat) (hj : safe j) (small : j ≤ 79) := stays j hj (by omega)
    obtain ⟨sep,protect⟩ := apart e List.mem_cons_self
    rw [List.length_cons] at sep
    have docs (x : Request) (hx : x ∈ xs) : Ready H W b pos s x := by
      have hy := List.mem_cons_of_mem e hx
      have hx' := rd x hy
      obtain ⟨first,second⟩ := protect x hy
      exact hx'.change (stays _ (by have := hx'.read; unfold safe; omega) first)
        (stays _ (by have := hx'.bank; unfold safe; omega) second)
    have rest : QuotaK.Tape s (a+4) (tape xs) := by
      change QuotaK.Tape m (a+4) (tape xs) at tail
      apply QuotaK.tape_congr tail
      intro j hj hr
      rw [tape_length] at hr
      exact stays j (by unfold safe; omega) (by omega)
    have ok := fits.tail (t:=s) (fun x hx =>
      delta x.dst (by have := (docs x hx).high; unfold safe; omega))
    have flag := (fixed 2 (by decide) (by decide)).trans zero
    obtain ⟨t,work,done,empty,out⟩ := ih flag ((fixed 3 (by decide) (by decide)).trans one)
      next len ((fixed 29 (by decide) (by decide)).trans base)
      ((fixed 46 (by decide) (by decide)).trans mod) docs rest (by omega) endAt apart.tail ok
    rw [show 23*(xs.length+1)+1 = 1+21+1+(23*xs.length+1) by omega]
    refine ⟨_,.again reg (by rw [rem]; omega) run (reg.down (by decide))
      (Int.le_of_eq flag) work,?_,empty,?_⟩
    · rwa [show a+4*(xs.length+1) = a+4+4*xs.length by omega]
    · intro j hj
      rw [out j hj,delta j hj,owed_cons,Int.natCast_add,Int.add_assoc]

end MSSC.RAM.Flow.CollectK
