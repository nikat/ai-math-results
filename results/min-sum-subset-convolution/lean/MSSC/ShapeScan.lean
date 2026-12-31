import MSSC.ShapeStep

/-! The output consists of exactly the filtered coordinate weights,
in the original order. The counters refer to the unfiltered slice. -/
namespace MSSC.RAM.Flow.ShapeK
open Covering Covering.Quota

variable {n H W a b r x y N : Nat} {m t : Mem} {F C D : Index n}
  {is : List (Fin n)}

def scan := Cmd.loop 20 2 step

theorem scan_eval (h : StateAt m a b is.length x y F C D)
    (read : QuotaK.Tape m a (weights is)) (bits : 2*n+7 ≤ W)
    (lo : 80 ≤ a) (sep : a+is.length ≤ b) (far : Addr H W (b+is.length))
    (dx : Addr H W (x+is.length)) (dy : Addr H W (y+is.length)) :
    ∃ t, Eval H W scan m t (20*is.length + 3*(is.filter (bitsOf F)).length + 1) ∧
      StateAt t (a+is.length) (b+(is.filter (bitsOf F)).length) 0
        (x+is.countP (bitsOf C)) (y+is.countP (bitsOf D)) F C D ∧
      QuotaK.Tape t b (weights (is.filter (bitsOf F))) ∧
      Frame b (is.filter (bitsOf F)).length m t := by
  have reg := far.down (j:=20) (by omega)
  induction is generalizing a b m x y with
  | nil =>
    exact ⟨m,.done reg (by rw [h.left]; simp),h,by trivial,fun _ _ _ => rfl⟩
  | cons i is ih =>
    rw [List.length_cons] at h sep far dx dy ⊢
    obtain ⟨item,tail⟩ := read
    obtain ⟨s,ev,next,out,keep⟩ := step_eval i h item bits lo (by omega) (far.down (by omega))
      (far.down (by omega)) (dx.down (by omega)) (dy.down (by omega)) (far.down (by omega))
    have tape : QuotaK.Tape s (a+1) (weights is) := by
      apply QuotaK.tape_congr tail
      intro j hj top
      change j < a+1+(weights is).length at top
      rw [weights,List.length_map] at top
      exact keep j (by omega) (by omega)
    have small (v : Bool) : v.toNat ≤ 1 := by cases v <;> decide
    have e := small (bitsOf F i)
    obtain ⟨t,run,state,values,save⟩ := ih next tape (by omega) (by omega) (far.down (by omega))
      (dx.down (by have := small (bitsOf C i); omega)) (dy.down (by have := small (bitsOf D i); omega))
    rw [length_step,count_step,count_step,
      show a+(is.length+1) = a+1+is.length by omega,
      ←Nat.add_assoc b,←Nat.add_assoc x,←Nat.add_assoc y]
    have total := Eval.again reg (by rw [h.left]; omega) ev (reg.down (by decide))
      (Int.le_of_eq next.zero) run
    refine ⟨t,?_,state,?_,keep.trans save⟩
    · rw [show 20*(is.length+1)+3*((bitsOf F i).toNat+(is.filter (bitsOf F)).length)+1 =
          1+(18+3*(bitsOf F i).toNat)+1+(20*is.length+3*(is.filter (bitsOf F)).length+1) by omega]
      exact total
    · cases on : bitsOf F i with
      | false =>
        rw [List.filter_cons_of_neg (by simp [on])]
        rw [on] at values
        exact values
      | true =>
        rw [List.filter_cons_of_pos on]
        rw [on] at values save
        exact ⟨(save _ (by omega) (by simp)).trans (out on),values⟩

end MSSC.RAM.Flow.ShapeK
