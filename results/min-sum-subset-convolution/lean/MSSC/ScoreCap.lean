import MSSC.FlowStep

/-! Compare the weighted trial count with its allowed capacity.
A positive difference rejects the trial with score minus one. -/
namespace MSSC.RAM.Flow.ScoreK

variable {H W M u N A C : Nat} {m : Mem}

private theorem sub_data {x y : Nat} (hx : Data W (x : Int)) (hy : Data W (y : Int)) :
    Data W ((x : Int) - y) := by
  have bound (v : Nat) (hv : Data W (v : Int)) (le : ((x : Int)-y).natAbs ≤ v) :
      Data W ((x : Int)-y) := by
    have addr : Addr (v+1) W v := ⟨Nat.le_refl _,hv⟩
    exact (addr.down le).width
  by_cases h : x ≤ y
  · exact bound y hy (by omega)
  · exact bound x hx (by omega)

def compareCap : Cmd :=
  .seq (.op (.mul 11 61 58))
  (.seq (.op (.mul 11 11 27))
  (.seq (.op (.mul 12 62 55)) (.op (.sub 11 11 12))))

theorem compareCap_eval (scale : m 61 = M) (factor : m 58 = u) (count : m 27 = N)
    (allow : m 62 = A) (cap : m 55 = C) (regs : Addr H W 79)
    (dm : Data W ↑(M*u : Nat)) (dn : Data W ↑(M*u*N : Nat)) (da : Data W ↑(A*C : Nat)) :
    ∃ t, Eval H W compareCap m t 4 ∧ t 11 = ↑(M*u*N : Nat) - ↑(A*C : Nat) ∧
      (∀ j, j < 11 ∨ 15 < j → t j = m j) := by
  have r₁₁ := regs.down (j:=11) (by decide)
  have r₁₂ := regs.down (j:=12) (by decide)
  let s := write m 11 (M*u : Nat)
  let t := write s 11 (M*u*N : Nat)
  let v := write t 12 (A*C : Nat)
  have e₁ := Eval.binary .mul (m:=m) r₁₁ (regs.down (j:=61) (by decide))
    (regs.down (j:=58) (by decide)) dm (by simp [Bin.apply,scale,factor])
  have e₂ := Eval.binary .mul (m:=s) r₁₁ r₁₁ (regs.down (j:=27) (by decide)) dn
    (by simp [Bin.apply,s,write,count])
  have e₃ := Eval.binary .mul (m:=t) r₁₂ (regs.down (j:=62) (by decide))
    (regs.down (j:=55) (by decide)) da (by simp [Bin.apply,t,s,write,allow,cap])
  have e₄ := Eval.binary .sub (m:=v) r₁₁ r₁₁ r₁₂ (sub_data dn da)
    (by simp [Bin.apply,v,t,write])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq e₄)),write_same ..,?_⟩
  intro j hj
  simp [v,t,s,write,show j ≠ 11 by omega,show j ≠ 12 by omega]

def reject : Cmd := .op (.literal 54 (-1))

theorem reject_eval (regs : Addr H W 79) :
    ∃ t, Eval H W reject m t 1 ∧ t 54 = -1 ∧ (∀ j, j ≠ 54 → t j = m j) := by
  have fit : Data W (-1) := (regs.down (j:=1) (by decide)).width
  exact ⟨_,.op (.literal (regs.down (by decide)) fit),write_same ..,fun _ hj => write_other hj _ _⟩

end MSSC.RAM.Flow.ScoreK
