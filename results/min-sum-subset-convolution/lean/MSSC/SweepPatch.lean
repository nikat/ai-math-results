import MSSC.SweepState

/-! Apply a list of distinct destination/value pairs. Destinations
lie below the tape, so each remaining pair stays readable. -/
namespace MSSC.RAM.Flow.SweepK

variable {H W a d v r : Nat} {m : Mem} {xs : List (Nat × Nat)}

def pairs (xs : List (Nat × Nat)) := xs.flatMap fun p => [p.1,p.2]

theorem pairs_length (xs : List (Nat × Nat)) : (pairs xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,Nat.mul_succ,pairs,List.flatMap_cons,List.length_append,Nat.add_comm]
    exact congrArg (· + 2) ih

private def patchStep : Cmd :=
  .seq (.op (.load 13 11))
  (.seq (.op (.add 11 11 3))
  (.seq (.op (.load 14 11))
  (.seq (.op (.add 11 11 3))
  (.seq (.op (.sub 12 12 3))
        (.op (.store 13 14))))))

private theorem patchStep_eval (o : m 3 = 1) (ptr : m 11 = a) (rem : m 12 = ↑(r+1 : Nat))
    (dst : m a = d) (value : m (a+1) = v) (lo : 80 ≤ d) (sep : d < a)
    (fit : Data W (v : Int)) (far : Addr H W (a+2*(r+1))) :
    ∃ t, Eval H W patchStep m t 6 ∧ t 11 = ↑(a+2 : Nat) ∧ t 12 = r ∧ t d = v ∧
      (∀ j, j < 11 ∨ 15 < j → j ≠ d → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 14) : Addr H W j := far.down (by omega)
  have ptrReg := reg 11 (by decide)
  have ctr := reg 12 (by decide)
  have addr := reg 13 (by decide)
  have val := reg 14 (by decide)
  have unit := reg 3 (by decide)
  have cell := far.down (j:=a+1) (by omega)
  have target := far.down (j:=d) (by omega)
  let s₁ := write m 13 d
  let s₂ := write s₁ 11 (a+1 : Nat)
  let s₃ := write s₂ 14 v
  let s₄ := write s₃ 11 (a+2 : Nat)
  let s₅ := write s₄ 12 r
  have e₁ := Eval.load addr ptrReg (far.down (by omega)) target.data ptr dst
  have e₂ := Eval.binary .add (m:=s₁) ptrReg ptrReg unit cell.data
    (by simp [Bin.apply,s₁,write,ptr,o])
  have e₃ := Eval.load (m:=s₂) val ptrReg cell fit (write_same ..)
    (by simp [s₂,s₁,write,show a+1 ≠ 11 by omega,show a+1 ≠ 13 by omega,value])
  have e₄ := Eval.binary .add (m:=s₃) ptrReg ptrReg unit (far.down (j:=a+2) (by omega)).data
    (by simp [Bin.apply,s₃,s₂,s₁,write,o]; omega)
  have e₅ := Eval.binary .sub (m:=s₄) ctr ctr unit (far.down (j:=r) (by omega)).data
    (by simp [Bin.apply,s₄,s₃,s₂,s₁,write,rem,o])
  have e₆ := Eval.store (m:=s₅) addr val target fit
    (by simp [s₅,s₄,s₃,s₂,s₁,write]) (by simp [s₅,s₄,s₃,write])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq e₆)))),?_,?_,write_same ..,?_⟩
  · simp [s₅,s₄,write,show 11 ≠ d by omega]
  · simp [s₅,write,show 12 ≠ d by omega]
  · intro j hj ne
    simp [s₅,s₄,s₃,s₂,s₁,write,ne,show j ≠ 11 by omega,show j ≠ 12 by omega,
      show j ≠ 13 by omega,show j ≠ 14 by omega]

def patch := Cmd.loop 12 2 patchStep

theorem patch_eval (z : m 2 = 0) (o : m 3 = 1) (ptr : m 11 = a) (rem : m 12 = xs.length)
    (tape : QuotaK.Tape m a (pairs xs)) (lo : 80 ≤ a) (far : Addr H W (a+2*xs.length))
    (safe : ∀ p ∈ xs, 80 ≤ p.1 ∧ p.1 < a ∧ Data W (p.2 : Int))
    (nd : (xs.map Prod.fst).Nodup) :
    ∃ t, Eval H W patch m t (8*xs.length+1) ∧ (∀ p ∈ xs, t p.1 = p.2) ∧
      (∀ j, j < 11 ∨ 15 < j → j ∉ xs.map Prod.fst → t j = m j) := by
  induction xs generalizing a m with
  | nil =>
    exact ⟨m,.done (far.down (by omega)) (by simp [rem]),by simp,fun _ _ _ => rfl⟩
  | cons p xs ih =>
    rw [List.length_cons] at rem far ⊢
    rw [List.map_cons,List.nodup_cons] at nd
    change QuotaK.Tape m a (p.1::p.2::pairs xs) at tape
    obtain ⟨low,sep,fit⟩ := safe _ List.mem_cons_self
    obtain ⟨s,ev,next,len,head,keep⟩ :=
      patchStep_eval o ptr rem tape.1 tape.2.1 low sep fit far
    have zero := (keep 2 (by decide) (by omega)).trans z
    have one := (keep 3 (by decide) (by omega)).trans o
    have tail : QuotaK.Tape s (a+2) (pairs xs) :=
      QuotaK.tape_congr tape.2.2 (fun j _ _ => keep j (by omega) (by omega))
    have rest (u : Nat × Nat) (hu : u ∈ xs) : 80 ≤ u.1 ∧ u.1 < a+2 ∧ Data W (u.2 : Int) := by
      obtain ⟨h₁,h₂,h₃⟩ := safe _ (List.mem_cons_of_mem _ hu)
      exact ⟨h₁,by omega,h₃⟩
    obtain ⟨t,run,out,save⟩ := ih zero one next len tail (by omega) (far.down (by omega)) rest nd.2
    rw [show 8*(xs.length+1)+1 = 1+6+1+(8*xs.length+1) by omega]
    refine ⟨t,.again (far.down (by omega)) (by rw [rem]; omega) ev (far.down (by omega))
      (Int.le_of_eq zero) run,?_,?_⟩
    · exact List.forall_mem_cons.mpr ⟨(save p.1 (by omega) nd.1).trans head,out⟩
    · intro j hj away
      rw [List.map_cons,List.mem_cons,not_or] at away
      exact (save j hj away.2).trans (keep j hj away.1)

end MSSC.RAM.Flow.SweepK
