import MSSC.BundleJob
import MSSC.BundleControl

/-! Fold over a table of split pointers with one copy of the code.
Every iteration reuses the same temporary region. -/
namespace MSSC.RAM.Flow.BundleK
open Covering Covering.Bundle ExactFilter ScoreK

variable {V H W T a d A B : Nat} {m t v : Mem} {R : Nat → Prop} {c : Cmd}

variable {xs : List Job}

def sumCount (xs : List Job) := (xs.map Job.count).sum
def sumCap (xs : List Job) := (xs.map Job.cap).sum
def sumTime (xs : List Job) := (xs.map Job.price).sum

def visit (c : Cmd) := Cmd.seq (dispatch c) accumulate
def visitAll (c : Cmd) := Cmd.loop 66 2 (visit c)

theorem visits_eval
    (safe : SafeRegs R) (jobs : ∀ e ∈ xs, Runs c V H W R v e)
    (anc : Anchor (fixed R) v m) (z : m 2 = 0) (one : m 3 = 1) (mod : m 46 = V)
    (src : m 65 = a) (rem : m 66 = xs.length) (cnt : m 67 = A) (cap : m 68 = B)
    (input : QuotaK.Tape m a (xs.map Job.ptr))
    (keep : ∀ j, a ≤ j → j < a+xs.length → fixed R j)
    (reg : Addr H W 79) (far : Addr H W (a+xs.length))
    (fee : Data W (↑(A+sumCount xs : Nat))) (dc : Data W (↑(B+sumCap xs : Nat))) :
    ∃ t l, l ≤ sumTime xs + 7*xs.length+1 ∧ Eval H W (visitAll c) m t l ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 67 = ↑(A+sumCount xs : Nat) ∧ t 68 = ↑(B+sumCap xs : Nat) ∧
      t 64 = m 64 ∧ (∀ j, live R j → t j = m j) := by
  have counter := reg.down (j:=66) (by decide)
  induction xs generalizing m a A B with
  | nil =>
    exact ⟨_,_,by simp [sumTime],.done counter (by simp [rem]),z,one,cnt,cap,rfl,fun _ _ => rfl⟩
  | cons e xs ih =>
    rw [List.length_cons] at rem keep far
    rw [List.map_cons,QuotaK.Tape] at input
    have counts : sumCount (e::xs) = e.count+sumCount xs := List.sum_cons
    have caps : sumCap (e::xs) = e.cap+sumCap xs := List.sum_cons
    rw [counts,← Nat.add_assoc] at fee
    rw [caps,← Nat.add_assoc] at dc
    obtain ⟨u,l,time,run,zero,unit,x,y,fr⟩ :=
      dispatch_eval (jobs e List.mem_cons_self) anc z one mod src input.1 reg (far.down (by omega))
    have same (j : Nat) (hj : 64 ≤ j ∧ j ≤ 68) := fr j (.inr hj)
    obtain ⟨w,add,next,left,cnt',cap',save⟩ := accumulate_eval zero unit x y
      ((same 65 (by decide)).trans src) ((same 66 (by decide)).trans rem)
      ((same 67 (by decide)).trans cnt) ((same 68 (by decide)).trans cap) reg
      (far.down (by omega)) (far.down (by omega)).data
      (data_le fee (Nat.le_add_right ..)) (data_le dc (Nat.le_add_right ..))
    have pass (j : Nat) (hj : live R j) : w j = m j := by
      refine (save j ?_).trans (fr j (.inl hj))
      rcases hj with h | h
      · have := safe j h.1
        omega
      · omega
    have pre : Anchor (fixed R) v w :=
      fun j hj => (pass j (.inl hj)).trans (anc j hj)
    have rest : QuotaK.Tape w (a+1) (xs.map Job.ptr) := by
      apply QuotaK.tape_congr input.2
      intro j hj top
      rw [List.length_map] at top
      exact pass j (.inl (keep j (by omega) (by omega)))
    have z' := (save 2 (by decide)).trans zero
    obtain ⟨t,r,le,loop,z₀,o₀,out,limit,base,frame⟩ :=
      ih (fun y hy => jobs y (List.mem_cons_of_mem _ hy)) pre z'
        ((save 3 (by decide)).trans unit) ((pass 46 (.inr (.inl rfl))).trans mod)
        next left cnt' cap' rest (fun j hj top => keep j (by omega) (by omega))
        (far.down (by omega)) fee dc
    refine ⟨_,_,?_,.again counter (by rw [rem]; omega) (run.seq add) (reg.down (by decide))
      (Int.le_of_eq z') loop,z₀,o₀,?_,?_,base.trans
        ((save 64 (by decide)).trans (same 64 (by decide))),fun j hj => (frame j hj).trans (pass j hj)⟩
    · have cost : sumTime (e::xs) = e.price + sumTime xs := List.sum_cons
      rw [cost,List.length_cons]
      omega
    · rw [counts,← Nat.add_assoc]; exact out
    · rw [caps,← Nat.add_assoc]; exact limit

end MSSC.RAM.Flow.BundleK
