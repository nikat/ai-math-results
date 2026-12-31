import MSSC.FlowStep
import MSSC.KronWidth

/-! Finish one slice after the weight cursor has reached its end.
Underflow leaves a zero residual quota and sets the failure flag.
The third header slot is reserved for the radix. -/
namespace MSSC.RAM.Flow.ShapeK

variable {H W n b L x q N : Nat} {m : Mem} {bad : Bool}

private def residualQuota : Cmd :=
  .seq (.op (.sub 11 18 23))
    (.branch 11 2 (.seq (.op (.add 7 3 2)) (.op (.add 12 2 2))) (.op (.sub 12 23 18)))

private theorem residualQuota_eval (z : m 2 = 0) (one : m 3 = 1) (count : m 18 = x)
    (need : m 23 = q) (flag : m 7 = if bad then 1 else 0)
    (small : x ≤ n+1) (bound : q ≤ n+1) (bits : 2*n+7 ≤ W) (regs : Addr H W 25) :
    ∃ t l, l ≤ 5 ∧ Eval H W residualQuota m t l ∧ t 12 = ↑(q-x : Nat) ∧
      t 7 = (if bad || decide (q<x) then 1 else 0) ∧
      (∀ j, j ≠ 7 → j ≠ 11 → j ≠ 12 → t j = m j) := by
  have power : n+1 ≤ 2^n := Nat.lt_two_pow_self
  have fit (v : Int) (le : v.natAbs ≤ n+1) : Data W v :=
    Nat.le_trans (Kron.width_of_pow (Nat.le_trans le power)) (by omega)
  have r₂ := regs.down (j:=2) (by decide)
  have r₃ := regs.down (j:=3) (by decide)
  have r₁₁ := regs.down (j:=11) (by decide)
  have r₁₂ := regs.down (j:=12) (by decide)
  have r₁₈ := regs.down (j:=18) (by decide)
  have r₂₃ := regs.down (j:=23) (by decide)
  let u := write m 11 ((x : Int)-q)
  have ev := Eval.binary .sub (m:=m) r₁₁ r₁₈ r₂₃ (fit (↑x-q) (by omega))
    (by rw [Bin.apply,count,need])
  by_cases lt : q < x
  · let v := write u 7 1
    have set := Eval.binary .add (m:=u) (regs.down (j:=7) (by decide)) r₃ r₂
      (fit 1 (by omega)) (by simp [Bin.apply,u,write,one,z])
    have clear := Eval.binary .add (m:=v) r₁₂ r₂ r₂ (fit 0 (by omega))
      (by simp [Bin.apply,v,u,write,z])
    have test : 0 < u 11 := by simp only [u,write_same]; omega
    have ret : write v 12 0 2 ≤ 0 := by simp [v,u,write,z]
    refine ⟨_,5,by decide,ev.seq (.thenPos r₁₁ test (set.seq clear) r₂ ret),?_,?_,?_⟩
    · rw [write_same]; omega
    · simp [v,write,lt]
    · intro j a b c
      simp [v,u,write,a,b,c]
  · have sub := Eval.binary .sub (m:=u) r₁₂ r₂₃ r₁₈ (fit ↑(q-x : Nat) (by omega))
      (by simp [Bin.apply,u,write,need,count]; omega)
    have test : u 11 ≤ 0 := by simp only [u,write_same]; omega
    refine ⟨_,3,by decide,ev.seq (.elseNonpos r₁₁ test sub),write_same ..,?_,?_⟩
    · simp [u,write,lt,flag]
    · intro j _ b c
      simp [u,write,b,c]

private def closeHeader : Cmd :=
  .seq (.op (.add 13 25 3))
  (.seq (.op (.add 14 13 3))
  (.seq (.op (.add 14 14 3))
  (.seq (.op (.sub 14 17 14))
  (.seq (.op (.store 25 14))
  (.seq (.op (.store 13 12))
  (.seq (.op (.add 25 17 2)) (.op (.sub 24 24 3))))))))

private theorem closeHeader_eval (z : m 2 = 0) (one : m 3 = 1)
    (need : m 12 = q) (dst : m 17 = ↑(b+3+L : Nat))
    (rem : m 24 = ↑(N+1 : Nat)) (base : m 25 = b)
    (lo : 80 ≤ b) (far : Addr H W (b+3+L)) (ctr : Addr H W N) (fit : Data W q) :
    ∃ t, Eval H W closeHeader m t 8 ∧ t b = L ∧ t (b+1) = q ∧
      t 25 = ↑(b+3+L : Nat) ∧ t 24 = N ∧
      (∀ j, j ≠ 13 → j ≠ 14 → j ≠ 24 → j ≠ 25 → j ≠ b → j ≠ b+1 → t j = m j) := by
  have reg (j : Nat) (le : j ≤ 25) : Addr H W j := far.down (by omega)
  have r₃ := reg 3 (by decide)
  have r₁₃ := reg 13 (by decide)
  have r₁₄ := reg 14 (by decide)
  have r₁₇ := reg 17 (by decide)
  have r₂₄ := reg 24 (by decide)
  have r₂₅ := reg 25 (by decide)
  have next := far.down (j:=b+1) (by omega)
  have size := far.down (j:=L) (by omega)
  let s₁ := write m 13 (b+1 : Nat)
  let s₂ := write s₁ 14 (b+2 : Nat)
  let s₃ := write s₂ 14 (b+3 : Nat)
  let s₄ := write s₃ 14 L
  let s₅ := write s₄ b L
  let s₆ := write s₅ (b+1) q
  let s₇ := write s₆ 25 (b+3+L : Nat)
  have e₁ := Eval.binary .add (m:=m) r₁₃ r₂₅ r₃ next.data
    (by simp [Bin.apply,base,one])
  have e₂ := Eval.binary .add (m:=s₁) r₁₄ r₁₃ r₃ (far.down (j:=b+2) (by omega)).data
    (by simp [Bin.apply,s₁,write,one] <;> omega)
  have e₃ := Eval.binary .add (m:=s₂) r₁₄ r₁₄ r₃ (far.down (j:=b+3) (by omega)).data
    (by simp [Bin.apply,s₂,s₁,write,one] <;> omega)
  have e₄ := Eval.binary .sub (m:=s₃) r₁₄ r₁₇ r₁₄ size.data
    (by simp [Bin.apply,s₃,s₂,s₁,write,dst] <;> omega)
  have e₅ := Eval.store (m:=s₄) r₂₅ r₁₄ (far.down (j:=b) (by omega)) size.data
    (by simp [s₄,s₃,s₂,s₁,write,base]) (write_same ..)
  have e₆ := Eval.store (m:=s₅) r₁₃ (reg 12 (by decide)) next fit
    (by simp [s₅,s₄,s₃,s₂,s₁,write,show 13 ≠ b by omega])
    (by simp [s₅,s₄,s₃,s₂,s₁,write,show 12 ≠ b by omega,need])
  have same (j : Nat) (le : j ≤ 25) (a : j ≠ 13) (d : j ≠ 14) : s₆ j = m j := by
    simp [s₆,s₅,s₄,s₃,s₂,s₁,write,a,d,show j ≠ b by omega,show j ≠ b+1 by omega]
  have e₇ := Eval.binary .add (m:=s₆) r₂₅ r₁₇ (reg 2 (by decide)) far.data
    (by simp only [Bin.apply,same 17 (by decide) (by decide) (by decide),
      same 2 (by decide) (by decide) (by decide),dst,z,Int.add_zero])
  have e₈ := Eval.binary .sub (m:=s₇) r₂₄ r₂₄ r₃ ctr.data
    (by simp [Bin.apply,s₇,write,same 24 (by decide) (by decide) (by decide),
      same 3 (by decide) (by decide) (by decide),rem,one])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq e₈)))))),?_,?_,?_,write_same ..,?_⟩
  · simp [s₇,s₆,s₅,write,show b ≠ 24 by omega,show b ≠ 25 by omega]
  · simp [s₇,s₆,write,show b+1 ≠ 24 by omega,show b+1 ≠ 25 by omega]
  · simp [s₇,write]
  · intro j hj hj' a c d e
    simp [s₇,s₆,s₅,s₄,s₃,s₂,s₁,write,hj,hj',a,c,d,e]

def finish : Cmd := .seq residualQuota closeHeader

theorem finish_eval (z : m 2 = 0) (one : m 3 = 1)
    (dst : m 17 = ↑(b+3+L : Nat)) (count : m 18 = x) (need : m 23 = q)
    (rem : m 24 = ↑(N+1 : Nat)) (base : m 25 = b) (flag : m 7 = if bad then 1 else 0)
    (lo : 80 ≤ b) (far : Addr H W (b+3+L)) (ctr : Addr H W N)
    (small : x ≤ n+1) (bound : q ≤ n+1) (bits : 2*n+7 ≤ W) :
    ∃ t l, l ≤ 20 ∧ Eval H W finish m t l ∧ t b = L ∧ t (b+1) = ↑(q-x : Nat) ∧
      t 25 = ↑(b+3+L : Nat) ∧ t 24 = N ∧ t 7 = (if bad || decide (q<x) then 1 else 0) ∧
      (∀ j, (j < 11 ∨ 16 < j) → j ≠ 24 → j ≠ 25 → j ≠ 7 → j ≠ b → j ≠ b+1 → t j = m j) := by
  obtain ⟨u,l,time,ev,val,fail,keep⟩ := residualQuota_eval z one count need flag small bound bits
    (far.down (by omega))
  have same (j : Nat) (le : j < 7 ∨ 12 < j) := keep j (by omega) (by omega) (by omega)
  have power : n+1 ≤ 2^n := Nat.lt_two_pow_self
  have fit : Data W ↑(q-x : Nat) :=
    Nat.le_trans (Kron.width_of_pow (m:=n) (by simp; omega)) (by omega)
  obtain ⟨t,run,len,out,ptr,left,save⟩ := closeHeader_eval
    ((same _ (by decide)).trans z) ((same _ (by decide)).trans one) val
    ((same _ (by decide)).trans dst) ((same _ (by decide)).trans rem)
    ((same _ (by decide)).trans base) lo far ctr fit
  refine ⟨_,_,by omega,ev.seq run,len,out,ptr,left,?_,?_⟩
  · exact (save _ (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega)).trans fail
  · intro j hj a b' c d e
    exact (save _ (by omega) (by omega) a b' d e).trans (keep _ c (by omega) (by omega))

end MSSC.RAM.Flow.ShapeK
