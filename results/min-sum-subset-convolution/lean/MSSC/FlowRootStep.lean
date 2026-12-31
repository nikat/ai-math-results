import MSSC.FlowRootBase
import MSSC.FlowRootInit
import MSSC.FlowBisect

/-! One RAM bisection step. A strictly positive square discrepancy
lowers the upper endpoint. Equality advances the lower endpoint, so
the loop includes an exact square in the retained interval. -/
namespace MSSC.RAM.Flow.Root

theorem step_eval {m : Mem} {q a b w H W : Nat} (inv : Inv m q a b)
    (reg : Addr H W 19) (bits : 2*w+4 ≤ W) (small : q < 2^w)
    (upper : b ≤ 2^w) (gap : a+1 < b) :
    ∃ t k, k ≤ 9 ∧ Eval H W body m t k ∧ Same m t ∧
      (if q < mid a b * mid a b then Inv t q a (mid a b) else Inv t q (mid a b) b) := by
  have r₃ : Addr H W 3 := reg.down (by decide)
  have r₇ : Addr H W 7 := reg.down (by decide)
  have r₉ : Addr H W 9 := reg.down (by decide)
  have r₁₁ : Addr H W 11 := reg.down (by decide)
  have r₁₃ : Addr H W 13 := reg.down (by decide)
  have r₁₇ : Addr H W 17 := reg.down (by decide)
  let r := mid a b
  obtain ⟨lo,hi,_,_⟩ := mid_split (h:=w) gap (by rw [Nat.pow_succ]; omega)
  have bounded : r ≤ 2^w := Nat.le_trans (Nat.le_of_lt hi) upper
  have square : r*r ≤ 2^(2*w) := by
    rw [Nat.two_mul, Nat.pow_add]
    exact Nat.mul_self_le_mul_self bounded
  have grow : 2^w ≤ 2^(2*w) := Nat.pow_le_pow_right (by decide) (by omega)
  have fits (x : Int) (h : x.natAbs ≤ 2^(2*w) + 2^(2*w)) : Data W x := by
    apply Nat.le_trans (Kron.width_of_pow (m:=2*w+1) ?_) (by omega)
    rw [Nat.pow_succ, Nat.mul_two]
    exact h
  have sumFit := fits ((a : Int) + b) (by omega)
  have midFit := fits r (by omega)
  have sqFit := fits (r*r : Nat) (by omega)
  have diffFit := fits (((r*r : Nat) : Int) - q) (by omega)
  let m₁ := write m 17 ((a : Int) + b)
  let m₂ := write m₁ 17 r
  let m₃ := write m₂ 19 (r*r : Nat)
  let m₄ := write m₃ 19 (((r*r : Nat) : Int) - q)
  have e₁ := Eval.binary .add (m:=m) r₁₇ r₁₁ r₁₃ sumFit (by
    simp only [Bin.apply,inv.low,inv.high])
  have e₂ := Eval.binary .div (m:=m₁) r₁₇ r₁₇ r₇ midFit (by
    simp [Bin.apply,m₁,write,inv.two,r,mid_offset])
  have e₃ := Eval.binary .mul (m:=m₂) reg r₁₇ r₁₇ sqFit (by
    simp [Bin.apply,m₂,Int.natCast_mul])
  have e₄ := Eval.binary .sub (m:=m₃) reg reg r₉ diffFit (by
    simp [Bin.apply,m₃,m₂,m₁,write,inv.arg])
  have copy {j : Nat} (dst : Addr H W j) :
      Eval H W (.op (.add j 17 3)) m₄ (write m₄ j r) 1 :=
    Eval.binary .add dst r₁₇ r₃ midFit (by simp [Bin.apply,m₄,m₃,m₂,m₁,write,inv.zero])
  let low := if q < r*r then a else r
  let high := if q < r*r then r else b
  have branch : ∃ u k, k ≤ 3 ∧
      Eval H W (.branch 19 3 (.op (.add 13 17 3)) (.op (.add 11 17 3))) m₄ u k ∧
      Same m u ∧ u 11 = low ∧ u 13 = high := by
    by_cases pos : q < r*r
    · have test : 0 < m₄ 19 := by rw [show m₄ 19 = _ from write_same ..]; omega
      have back : write m₄ 13 r 3 ≤ 0 := by simp [m₄,m₃,m₂,m₁,write,inv.zero]
      refine ⟨_,3,by decide,.thenPos reg test (copy r₁₃) r₃ back,?_,?_⟩
      · intro j _ hj _ h₁₇ h₁₉
        simp [m₄,m₃,m₂,m₁,write,hj,h₁₇,h₁₉]
      · simp [low,high,pos,m₄,m₃,m₂,m₁,write,inv.low]
    · have test : m₄ 19 ≤ 0 := by rw [show m₄ 19 = _ from write_same ..]; omega
      refine ⟨_,2,by decide,.elseNonpos reg test (copy r₁₁),?_,?_⟩
      · intro j hj _ _ h₁₇ h₁₉
        simp [m₄,m₃,m₂,m₁,write,hj,h₁₇,h₁₉]
      · simp [low,high,pos,m₄,m₃,m₂,m₁,write,inv.high]
  obtain ⟨u,k,steps,ev,same,lower,higher⟩ := branch
  have fixed (j : Nat) (hj : j < 11) : u j = m j :=
    same j (by omega) (by omega) (by omega) (by omega) (by omega)
  have lt : low < high := by
    unfold low high
    split <;> assumption
  have bound : high ≤ 2^w := by unfold high; split <;> assumption
  obtain ⟨t,cond,stable,done⟩ := condition_eval (m:=u) (q:=q)
    ((fixed 3 (by decide)).trans inv.zero) ((fixed 5 (by decide)).trans inv.one)
    ((fixed 7 (by decide)).trans inv.two) ((fixed 9 (by decide)).trans inv.arg)
    lower higher reg bits lt bound
  refine ⟨t,1+(1+(1+(1+(k+2)))),by omega,e₁.seq (e₂.seq (e₃.seq (e₄.seq (ev.seq cond)))),?_,?_⟩
  · intro j h₁₁ h₁₃ h₁₅ h₁₇ h₁₉
    exact (stable j h₁₁ h₁₃ h₁₅ h₁₇ h₁₉).trans (same j h₁₁ h₁₃ h₁₅ h₁₇ h₁₉)
  · by_cases pos : q < r*r <;> simpa only [low,high,← show r = mid a b from rfl,pos,
      ↓reduceIte] using done

end MSSC.RAM.Flow.Root
