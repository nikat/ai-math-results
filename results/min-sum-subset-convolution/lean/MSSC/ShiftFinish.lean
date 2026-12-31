import MSSC.FlowStep

/-! After processing one address, advance the source cursor and add
its count to the running total. The counter and total are mirrored
in registers 16 and 27 for the outer loop. -/
namespace MSSC.RAM.Flow.ShiftK

variable {H W d N a A C : Nat} {m : Mem}

private def fetch : Cmd :=
  .seq (.op (.sub 11 49 3))
  (.seq (.op (.sub 12 11 3))
  (.seq (.op (.sub 13 12 3))
  (.seq (.op (.load 14 11))
  (.seq (.op (.load 15 12)) (.op (.load 16 13))))))

private theorem fetch_eval (base : m 49 = d) (rem : m (d-3) = ↑(N+1 : Nat))
    (src : m (d-2) = a) (old : m (d-1) = A) (one : m 3 = 1)
    (lo : 135 ≤ d) (sep : a < d-3) (far : Addr H W d)
    (dc : Data W ↑(N+1 : Nat)) (fit : Data W (A : Int)) :
    ∃ t, Eval H W fetch m t 6 ∧ t 11 = ↑(d-1 : Nat) ∧ t 12 = ↑(d-2 : Nat) ∧
      t 13 = ↑(d-3 : Nat) ∧ t 14 = A ∧ t 15 = a ∧ t 16 = ↑(N+1 : Nat) ∧
      (∀ j, j < 11 ∨ 16 < j → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 49) : Addr H W j := far.down (by omega)
  have r₃ := reg 3 (by decide)
  have r₁₁ := reg 11 (by decide)
  have r₁₂ := reg 12 (by decide)
  have r₁₃ := reg 13 (by decide)
  have d₁ := far.down (j:=d-1) (by omega)
  have d₂ := far.down (j:=d-2) (by omega)
  have d₃ := far.down (j:=d-3) (by omega)
  let u := write m 11 (d-1 : Nat)
  let v := write u 12 (d-2 : Nat)
  let w := write v 13 (d-3 : Nat)
  let s := write w 14 A
  let t := write s 15 a
  have e₁ := Eval.binary .sub (m:=m) r₁₁ (reg 49 (by decide)) r₃ d₁.data
    (by simp [Bin.apply,base,one] <;> omega)
  have e₂ := Eval.binary .sub (m:=u) r₁₂ r₁₁ r₃ d₂.data
    (by simp [Bin.apply,u,write,one] <;> omega)
  have e₃ := Eval.binary .sub (m:=v) r₁₃ r₁₂ r₃ d₃.data
    (by simp [Bin.apply,v,u,write,one] <;> omega)
  have frame (j : Nat) (hi : 13 < j) : w j = m j := by
    simp [w,v,u,write,show j ≠ 13 by omega,show j ≠ 12 by omega,show j ≠ 11 by omega]
  have e₄ := Eval.load (m:=w) (reg 14 (by decide)) r₁₁ d₁ fit
    (by simp [w,v,u,write]) ((frame _ (by omega)).trans old)
  have e₅ := Eval.load (m:=s) (reg 15 (by decide)) r₁₂ d₂
    (far.down (j:=a) (by omega)).data (by simp [s,w,v,write])
    ((write_other (by omega : d-2 ≠ 14) w _).trans ((frame _ (by omega)).trans src))
  have e₆ := Eval.load (m:=t) (reg 16 (by decide)) r₁₃ d₃ dc
    (by simp [t,s,w,write]) (by
      simp [t,s,write,show d-3 ≠ 14 by omega,show d-3 ≠ 15 by omega,
        frame (d-3) (by omega),rem])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq e₆)))),?_,?_,?_,?_,?_,write_same ..,?_⟩
  · simp [t,s,w,v,u,write]
  · simp [t,s,w,v,write]
  · simp [t,s,w,write]
  · simp [t,s,write]
  · simp [t,write]
  · intro j hj
    simp [t,s,w,v,u,write,show j ≠ 11 by omega,show j ≠ 12 by omega,show j ≠ 13 by omega,
      show j ≠ 14 by omega,show j ≠ 15 by omega,show j ≠ 16 by omega]

private def advance : Cmd :=
  .seq (.op (.sub 16 16 3))
  (.seq (.op (.add 15 15 3))
  (.seq (.op (.add 27 14 27))
  (.seq (.op (.store 13 16))
  (.seq (.op (.store 12 15)) (.op (.store 11 27))))))

def finish : Cmd := .seq fetch advance

theorem finish_eval (base : m 49 = d) (rem : m (d-3) = ↑(N+1 : Nat))
    (src : m (d-2) = a) (old : m (d-1) = A) (count : m 27 = C)
    (zero : m 2 = 0) (one : m 3 = 1)
    (lo : 135 ≤ d) (sep : a < d-3) (far : Addr H W d)
    (dc : Data W ↑(N+1 : Nat)) (fit : Data W (A : Int)) (sum : Data W ↑(A+C : Nat)) :
    ∃ t, Eval H W finish m t 12 ∧ t (d-3) = N ∧ t (d-2) = ↑(a+1 : Nat) ∧
      t (d-1) = ↑(A+C : Nat) ∧ t 16 = N ∧ t 27 = ↑(A+C : Nat) ∧ t 2 = 0 ∧ t 3 = 1 ∧
      (∀ j, (j < 11 ∨ 16 < j) → j ≠ 27 → j ≠ d-3 → j ≠ d-2 → j ≠ d-1 → t j = m j) := by
  obtain ⟨s,ev,p,q,r,acc,pos,num,save⟩ := fetch_eval base rem src old one lo sep far dc fit
  have reg (j : Nat) (hj : j ≤ 27) : Addr H W j := far.down (by omega)
  have r₃ := reg 3 (by decide)
  have r₁₅ := reg 15 (by decide)
  have r₁₆ := reg 16 (by decide)
  have r₂₇ := reg 27 (by decide)
  have dn : Data W (N : Int) := by
    have le : N.log2 ≤ (N+1).log2 := by
      by_cases h : N = 0
      · simp [h]
      exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le h) (by omega))
    exact Nat.le_trans (Nat.add_le_add_right le 2) dc
  have next := far.down (j:=a+1) (by omega)
  have unit := (save 3 (by decide)).trans one
  let u := write s 16 N
  let v := write u 15 (a+1 : Nat)
  let w := write v 27 (A+C : Nat)
  let y := write w (d-3) N
  let z := write y (d-2) (a+1 : Nat)
  let t := write z (d-1) (A+C : Nat)
  have e₁ := Eval.binary .sub (m:=s) r₁₆ r₁₆ r₃ dn (by simp [Bin.apply,num,unit])
  have e₂ := Eval.binary .add (m:=u) r₁₅ r₁₅ r₃ next.data
    (by simp [Bin.apply,u,write,pos,unit])
  have e₃ := Eval.binary .add (m:=v) r₂₇ (reg 14 (by decide)) r₂₇ sum
    (by simp [Bin.apply,v,u,write,acc,save 27 (by decide),count])
  have e₄ := Eval.store (m:=w) (reg 13 (by decide)) r₁₆ (far.down (j:=d-3) (by omega)) dn
    (by simp [w,v,u,write,r]) (by simp [w,v,u,write])
  have e₅ := Eval.store (m:=y) (reg 12 (by decide)) r₁₅ (far.down (j:=d-2) (by omega)) next.data
    (by simp [y,w,v,u,write,show 12 ≠ d-3 by omega,q])
    (by simp [y,w,v,write,show 15 ≠ d-3 by omega])
  have e₆ := Eval.store (m:=z) (reg 11 (by decide)) r₂₇ (far.down (j:=d-1) (by omega)) sum
    (by simp [z,y,w,v,u,write,show 11 ≠ d-3 by omega,show 11 ≠ d-2 by omega,p])
    (by simp [z,y,w,write,show 27 ≠ d-3 by omega,show 27 ≠ d-2 by omega])
  have low (j : Nat) (hj : j ≤ 27) : t j = w j := by
    simp [t,z,y,write,show j ≠ d-3 by omega,show j ≠ d-2 by omega,show j ≠ d-1 by omega]
  have frame (j : Nat) (hj : j < 11 ∨ 16 < j) (ne : j ≠ 27)
      (a : j ≠ d-3) (b : j ≠ d-2) (c : j ≠ d-1) : t j = m j := by
    simp [t,z,y,w,v,u,write,a,b,c,ne,show j ≠ 15 by omega,show j ≠ 16 by omega,save j hj]
  refine ⟨t,ev.seq (e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq e₆))))),?_,?_,write_same ..,
    ?_,?_,?_,?_,frame⟩
  · simp [t,z,y,write,show d-3 ≠ d-1 by omega,show d-3 ≠ d-2 by omega]
  · simp [t,z,write,show d-2 ≠ d-1 by omega]
  · rw [low 16 (by decide)]; simp [w,v,u,write]
  · exact (low 27 (by decide)).trans (write_same ..)
  · exact (frame _ (by decide) (by decide) (by omega) (by omega) (by omega)).trans zero
  · exact (frame _ (by decide) (by decide) (by omega) (by omega) (by omega)).trans one

end MSSC.RAM.Flow.ShiftK
