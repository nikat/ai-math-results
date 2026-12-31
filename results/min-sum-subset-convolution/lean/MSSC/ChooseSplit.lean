import MSSC.FlowStep
import MSSC.KronWidth

/-! Split a rank interval using the number of assignments that skip
the current position. The signed branch register is positive exactly
when the rank lies beyond this initial interval. -/
namespace MSSC.RAM.Flow.QuotaK

def split : Cmd :=
  .seq (.op (.sub 15 11 12))
  (.seq (.op (.mul 15 13 15))
  (.seq (.op (.div 15 15 11))
  (.seq (.op (.add 16 14 3))
  (.seq (.op (.sub 16 16 15))
        (.op (.sub 11 11 3))))))

theorem split_eval {H W n r h C q : Nat} {m : Mem} (rem : m 11 = ↑(r+1 : Nat))
    (need : m 12 = h) (total : m 13 = C) (rank : m 14 = q) (one : m 3 = 1)
    (valid : h ≤ r+1) (lt : q < C) (cap : C ≤ 2^n) (size : r+1 ≤ 2^n)
    (bits : 2*n+4 ≤ W) (regs : Addr H W 46) :
    ∃ t, Eval H W split m t 6 ∧ t 15 = ↑(C*(r+1-h)/(r+1) : Nat) ∧
      t 16 = ↑(q+1 : Nat) - ↑(C*(r+1-h)/(r+1) : Nat) ∧ t 11 = r ∧
      (∀ j, j ≠ 11 → j ≠ 15 → j ≠ 16 → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 46) : Addr H W j := regs.down hj
  have r₃ := reg 3 (by decide)
  have r₁₁ := reg 11 (by decide)
  have r₁₅ := reg 15 (by decide)
  have r₁₆ := reg 16 (by decide)
  let skip := C*(r+1-h)/(r+1)
  let diff := (↑(q+1 : Nat) : Int) - ↑skip
  have prod : C*(r+1-h) ≤ 2^(2*n) := by
    rw [Nat.two_mul,Nat.pow_add]
    exact Nat.mul_le_mul cap (by omega)
  have small : skip ≤ 2^(2*n) := Nat.le_trans (Nat.div_le_self ..) prod
  have pad : 2^n ≤ 2^(2*n) := Nat.pow_le_pow_right (by decide) (by omega)
  have data (i : Nat) (le : i ≤ 2^(2*n)) : Data W (i : Int) :=
    Nat.le_trans (Kron.width_of_pow (m:=2*n) (by simpa using le)) (by omega)
  have fit : Data W diff := by
    have bound : diff.natAbs ≤ 2^(2*n+1) := by
      apply Nat.le_trans (Int.natAbs_sub_le _ _)
      rw [Int.natAbs_natCast,Int.natAbs_natCast,Nat.pow_succ]
      omega
    exact Nat.le_trans (Kron.width_of_pow bound) (by omega)
  let a := write m 15 (r+1-h : Nat)
  let b := write a 15 (C*(r+1-h) : Nat)
  let c := write b 15 skip
  let d := write c 16 (q+1 : Nat)
  let e := write d 16 diff
  have e₁ := Eval.binary .sub (m:=m) r₁₅ r₁₁ (reg 12 (by decide)) (data (r+1-h) (by omega))
    (by rw [Bin.apply,rem,need,Int.natCast_sub valid])
  have e₂ := Eval.binary .mul (m:=a) r₁₅ (reg 13 (by decide)) r₁₅ (data _ prod)
    (by simp [Bin.apply,a,write,total])
  have e₃ := Eval.binary .div (m:=b) r₁₅ r₁₅ r₁₁ (data _ small)
    (by simp only [Bin.apply,b,a,write_same,write_other (by decide : 11 ≠ 15),rem,skip,Int.natCast_ediv])
  have e₄ := Eval.binary .add (m:=c) r₁₆ (reg 14 (by decide)) r₃ (data (q+1) (by omega))
    (by simp [Bin.apply,c,b,a,write,rank,one])
  have e₅ := Eval.binary .sub (m:=d) r₁₆ r₁₆ r₁₅ fit
    (by simp [Bin.apply,d,c,write,diff])
  have e₆ := Eval.binary .sub (m:=e) r₁₁ r₁₁ r₃ (data r (by omega))
    (by simp [Bin.apply,e,d,c,b,a,write,rem,one])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq e₆)))),?_,?_,write_same ..,?_⟩
  · simp [e,d,c,write,skip]
  · simp [e,diff,skip,write]
  · intro j h₁ h₂ h₃
    simp [e,d,c,b,a,write,h₁,h₂,h₃]

end MSSC.RAM.Flow.QuotaK
