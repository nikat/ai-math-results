import MSSC.PackRoundClose

/-! A cell contributes in exactly one round, irrespective of the
chosen filters and multiplicities. This includes an empty initial
population and any number of additional rounds after exhaustion. -/
namespace MSSC.Edition2.Rounds
open MSSC.Pack

variable {C R : Nat} {live done : Nat → Fin C → Bool}

structure History (R : Nat) (live done : Nat → Fin C → Bool) : Prop where
  initial : ∀ c, live 0 c = true
  step : ∀ i < R, Transition (live i) (done i) (live (i+1))

namespace History
variable (h : History R live done)
include h

theorem remaining {i : Nat} (le : i ≤ R) : 2^i * pop (live i) ≤ C := by
  induction i with
  | zero => rw [Nat.pow_zero,Nat.one_mul]; exact pop_le _
  | succ i ih =>
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (h.step i le).half) (ih (by omega))

theorem finish (enough : C < 2^R) (c : Fin C) : live R c = false := by
  apply pop_zero _ c
  apply Nat.eq_zero_of_not_pos
  intro pos
  exact Nat.not_le_of_lt enough (Nat.le_trans (Nat.le_mul_of_pos_right _ pos)
    (h.remaining (Nat.le_refl R)))

theorem balance {i : Nat} (le : i ≤ R) (c : Fin C) :
    (List.range i).countP (fun j => done j c) + (if live i c then 1 else 0) = 1 := by
  induction i with
  | zero => simp [h.initial c]
  | succ i ih =>
    have e := (h.step i le).balance c
    rw [List.range_succ,List.countP_append,List.countP_cons,List.countP_nil,
      Nat.zero_add,Nat.add_assoc,e]
    exact ih (by omega)

theorem count (enough : C < 2^R) (c : Fin C) :
    (List.range R).countP (fun i => done i c) = 1 := by
  simpa only [h.finish enough c,Bool.false_eq_true,ite_false,Nat.add_zero] using
    h.balance (Nat.le_refl R) c

theorem once (enough : C < 2^R) (c : Fin C) :
    ∃ i < R, done i c = true ∧ ∀ j < R, done j c = true → j = i := by
  have len := h.count enough c
  rw [List.countP_eq_length_filter] at len
  obtain ⟨i,eq⟩ := List.length_eq_one_iff.mp len
  have mem (j : Nat) : j < R ∧ done j c = true ↔ j = i := by
    rw [← List.mem_range,← List.mem_filter (p:=fun k => done k c),eq,List.mem_singleton]
  exact ⟨i,((mem i).mpr rfl).1,((mem i).mpr rfl).2,fun j hj on => (mem j).mp ⟨hj,on⟩⟩

theorem unique_round (enough : C < 2^R) (c : Fin C) :
    ∃ i : Fin R, done i.val c = true ∧ ∀ j : Fin R, done j.val c = true → j = i := by
  obtain ⟨i,hi,on,unique⟩ := h.once enough c
  exact ⟨⟨i,hi⟩,on,fun j p => Fin.ext (unique j.val j.isLt p)⟩

theorem sum (enough : C < 2^R) (c : Fin C) (x : Int) :
    accum (List.range R) (fun i => if done i c then x else 0) = x := by
  have eq (xs : List Nat) :
      accum xs (fun i => if done i c then x else 0) =
        (↑(xs.countP (fun i => done i c)) : Int) * x := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [accum_cons,ih,List.countP_cons]
      split <;> simp [Int.add_mul,Int.add_comm]
  rw [eq,h.count enough c,Int.natCast_one,Int.one_mul]

end History
end MSSC.Edition2.Rounds
