import MSSC.CellSumRows
import MSSC.CellSumStep

/-! Accumulate a block of corrected cell counts. The output pointer
and accumulator allow the caller to schedule successive blocks. -/
namespace MSSC.RAM.Flow.CellSumK
open Covering Covering.Tier

variable {H W a b d A N : Nat} {m t v : Mem} {xs : List Row}

def Tape (m : Mem) (a : Nat) : List Row → Prop
  | [] => True
  | x::xs => m a = x.dense ∧ m (a+1) = x.reports ∧ m (a+2) = x.kernel ∧ Tape m (a+3) xs

theorem Tape.change (h : Tape m a xs)
    (same : ∀ j, a ≤ j → j < a+3*xs.length → t j = m j) : Tape t a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨D,C,K,tail⟩ := h
    rw [List.length_cons] at same
    exact ⟨(same _ (by omega) (by omega)).trans D,(same _ (by omega) (by omega)).trans C,
      (same _ (by omega) (by omega)).trans K,ih tail (fun i hi top => same i (by omega) (by omega))⟩

def Good (W : Nat) (x : Row) :=
  0 < x.kernel ∧ x.dense = x.kernel*x.value+x.reports ∧
    Data W (x.dense : Int) ∧ Data W (x.kernel : Int)

def stable (j : Nat) := (j < 11 ∨ 15 < j) ∧ j ≠ 24 ∧ j ≠ 25 ∧ j ≠ 27
instance (j : Nat) : Decidable (stable j) := by unfold stable; infer_instance

def loop := Cmd.loop 25 2 step

theorem loop_eval (z : m 2 = 0) (one : m 3 = 1)
    (src : m 24 = a) (rem : m 25 = xs.length) (acc : m 27 = A)
    (input : Tape m a xs) (ok : ∀ x ∈ xs, Good W x) (lo : 80 ≤ a)
    (far : Addr H W (a+3*xs.length)) (fit : Data W ↑(A+(xs.map Row.value).sum : Nat)) :
    ∃ t, Eval H W loop m t (12*xs.length+1) ∧
      t 24 = ↑(a+3*xs.length : Nat) ∧ t 25 = 0 ∧ t 27 = ↑(A+(xs.map Row.value).sum : Nat) ∧
      (∀ j, stable j → t j = m j) := by
  have reg := far.down (j:=25) (by omega)
  induction xs generalizing m a A with
  | nil =>
    refine ⟨_,.done reg (by simp [rem]),src,?_,acc,fun _ _ => rfl⟩
    simpa using rem
  | cons x xs ih =>
    rw [List.length_cons] at rem far
    rw [List.map_cons,List.sum_cons,← Nat.add_assoc] at fit
    obtain ⟨D,C,K,rest⟩ := input
    obtain ⟨pos,eq,fd,fk⟩ := ok x List.mem_cons_self
    obtain ⟨v,ev,ptr,num,out,save⟩ :=
      step_eval z one src rem acc D C K eq pos (far.down (by omega)) lo
        (far.down (by omega)) (ScoreK.data_le fit (Nat.le_add_right ..)) fd fk
    have same (j : Nat) (hj : stable j) := save j hj.1 hj.2.1 hj.2.2.1 hj.2.2.2
    have zero := (same 2 (by decide)).trans z
    have tape := rest.change (t:=v) (fun j hj _ => same _ (by unfold stable; omega))
    obtain ⟨t,run,endAt,last,total,keep⟩ := ih zero ((same 3 (by decide)).trans one)
      ptr num out tape (fun r hr => ok r (List.mem_cons_of_mem _ hr)) (by omega)
      (far.down (by omega)) fit
    rw [List.length_cons,List.map_cons,List.sum_cons,← Nat.add_assoc,
      show 12*(xs.length+1)+1 = 1+10+1+(12*xs.length+1) by omega,
      show a+3*(xs.length+1) = a+3+3*xs.length by omega]
    exact ⟨_,.again reg (by rw [rem]; omega) ev (reg.down (by decide))
      (Int.le_of_eq zero) run,endAt,last,total,fun j hj => (keep j hj).trans (same j hj)⟩

end MSSC.RAM.Flow.CellSumK
