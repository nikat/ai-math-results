import MSSC.CellSumLoop
import MSSC.EmitLinear

/-! Sum the first fields of a report tape. The second fields are skipped,
so they need no extra size or sign hypothesis. -/
namespace MSSC.RAM.Flow.CellSumK

variable {H W a A N X : Nat} {m : Mem} {xs : List OrderK.Report}

def totalStep : Cmd :=
  .seq (.op (.load 11 24))
  (.seq (.op (.add 27 27 11))
  (.seq (.op (.add 24 24 3))
  (.seq (.op (.add 24 24 3))
        (.op (.sub 25 25 3)))))

private theorem totalStep_eval (one : m 3 = 1)
    (src : m 24 = a) (rem : m 25 = ↑(N+1 : Nat)) (acc : m 27 = A) (val : m a = X)
    (lo : 80 ≤ a) (far : Addr H W (a+2)) (ctr : Addr H W N)
    (fit : Data W ↑(A+X : Nat)) :
    ∃ t, Eval H W totalStep m t 5 ∧ t 24 = ↑(a+2 : Nat) ∧ t 25 = N ∧
      t 27 = ↑(A+X : Nat) ∧ (∀ j, stable j → t j = m j) := by
  have reg (i : Nat) (hi : i ≤ 27) : Addr H W i := far.down (by omega)
  have r₃ := reg 3 (by decide)
  have r₁₁ := reg 11 (by decide)
  have r₂₄ := reg 24 (by decide)
  have r₂₅ := reg 25 (by decide)
  have r₂₇ := reg 27 (by decide)
  let s₁ := write m 11 X
  let s₂ := write s₁ 27 (A+X : Nat)
  let s₃ := write s₂ 24 (a+1 : Nat)
  let s₄ := write s₃ 24 (a+2 : Nat)
  have e₁ := Eval.load r₁₁ r₂₄ (far.down (by omega))
    (ScoreK.data_le fit (Nat.le_add_left X A)) src val
  have e₂ := Eval.binary .add (m:=s₁) r₂₇ r₂₇ r₁₁ fit
    (by simp [Bin.apply,s₁,write,acc])
  have e₃ := Eval.binary .add (m:=s₂) r₂₄ r₂₄ r₃ (far.down (j:=a+1) (by omega)).data
    (by simp [Bin.apply,s₂,s₁,write,src,one])
  have e₄ := Eval.binary .add (m:=s₃) r₂₄ r₂₄ r₃ far.data
    (by simp [Bin.apply,s₃,s₂,s₁,write,one] <;> omega)
  have e₅ := Eval.binary .sub (m:=s₄) r₂₅ r₂₅ r₃ ctr.data
    (by simp [Bin.apply,s₄,s₃,s₂,s₁,write,rem,one])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅))),?_,write_same ..,?_,?_⟩
  · simp [s₄,write]
  · simp [s₄,s₃,s₂,write]
  · rintro j ⟨hj,p,q,r⟩
    simp [s₄,s₃,s₂,s₁,write,p,q,r,show j ≠ 11 by omega]

def total := Cmd.loop 25 2 totalStep

theorem total_eval (z : m 2 = 0) (one : m 3 = 1)
    (src : m 24 = a) (rem : m 25 = xs.length) (acc : m 27 = A)
    (input : OrderK.PairsTape m a xs) (lo : 80 ≤ a) (far : Addr H W (a+2*xs.length))
    (nonneg : ∀ e ∈ xs, 0 ≤ e.1)
    (fit : Data W ↑(A+(xs.map (fun e => e.1.toNat)).sum : Nat)) :
    ∃ t, Eval H W total m t (7*xs.length+1) ∧
      t 27 = ↑(A+(xs.map (fun e => e.1.toNat)).sum : Nat) ∧
      (∀ j, stable j → t j = m j) := by
  have reg := far.down (j:=25) (by omega)
  induction xs generalizing m a A with
  | nil => exact ⟨_,.done reg (by simp [rem]),acc,fun _ _ => rfl⟩
  | cons e xs ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨first,_,rest⟩ := input
    have val : m a = (x.toNat : Int) := first.trans (Int.toNat_of_nonneg
      (nonneg (x,y) List.mem_cons_self)).symm
    rw [List.length_cons] at rem far
    rw [List.map_cons,List.sum_cons,← Nat.add_assoc] at fit
    obtain ⟨v,ev,ptr,num,out,save⟩ :=
      totalStep_eval one src rem acc val lo (far.down (by omega)) (far.down (by omega))
        (ScoreK.data_le fit (Nat.le_add_right ..))
    have zero := (save 2 (by decide)).trans z
    have tape := rest.congr (t:=v) (fun j hj _ => save _ (by unfold stable; omega))
    obtain ⟨t,run,sum,keep⟩ := ih zero ((save 3 (by decide)).trans one)
      ptr num out tape (by omega) (far.down (by omega))
      (fun r hr => nonneg r (List.mem_cons_of_mem _ hr)) fit
    rw [List.length_cons,List.map_cons,List.sum_cons,← Nat.add_assoc,
      show 7*(xs.length+1)+1 = 1+5+1+(7*xs.length+1) by omega]
    exact ⟨_,.again reg (by rw [rem]; omega) ev (reg.down (by decide))
      (Int.le_of_eq zero) run,sum,fun j hj => (keep j hj).trans (save j hj)⟩

end MSSC.RAM.Flow.CellSumK
