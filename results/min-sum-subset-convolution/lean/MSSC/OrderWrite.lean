import MSSC.FlowStep
import MSSC.KronWidth

/-! Append the current key and signed payload only when register 15
is positive. Both paths consume one input record. -/
namespace MSSC.RAM.Flow.OrderK

private def appendPair : Cmd :=
  .seq (.op (.store 11 13))
  (.seq (.op (.add 11 11 3))
  (.seq (.op (.store 11 14))
        (.op (.add 11 11 3))))

def emit : Cmd := .seq (.branch 15 2 appendPair .skip) (.op (.sub 12 12 3))

theorem emit_eval {b K r w H W : Nat} {val : Int} {m : Mem}
    (ptr : m 11 = b) (keyIn : m 13 = K) (value : m 14 = val)
    (zero : m 2 = 0) (one : m 3 = 1) (rem : m 12 = ↑(r+1 : Nat)) (lo : 80 ≤ b)
    (last : Addr H W (b+2)) (ctr : Addr H W r)
    (bound : K ≤ 2^w) (payload : val.natAbs ≤ 2^w) (bits : w+4 ≤ W) :
    ∃ t l, l = (if 0 < m 15 then 7 else 2) ∧ Eval H W emit m t l ∧
      t 11 = ↑(b+if 0 < m 15 then 2 else 0 : Nat) ∧ t 12 = r ∧
      (0 < m 15 → t b = K ∧ t (b+1) = val) ∧
      (∀ j, j ≠ 11 → j ≠ 12 → (0 < m 15 → j ≠ b ∧ j ≠ b+1) → t j = m j) := by
  have reg (i : Nat) (hi : i ≤ 15) : Addr H W i := last.down (by omega)
  have r₃ := reg 3 (by decide)
  have r₁₁ := reg 11 (by decide)
  have r₁₂ := reg 12 (by decide)
  have r₁₅ := reg 15 (by decide)
  have dec {t : Mem} (rem' : t 12 = ↑(r+1 : Nat)) (one' : t 3 = 1) :=
    Eval.binary .sub (m:=t) r₁₂ r₁₂ r₃ ctr.data (by simp [Bin.apply,rem',one'])
  by_cases yes : 0 < m 15
  · have key : Data W (K : Int) :=
      Nat.le_trans (Kron.width_of_pow (v:=(K:Int)) bound) (by omega)
    have data : Data W val := Nat.le_trans (Kron.width_of_pow payload) (by omega)
    let a := write m b K
    let c := write a 11 (b+1 : Nat)
    let d := write c (b+1) val
    let e := write d 11 (b+2 : Nat)
    have e₁ := Eval.store r₁₁ (reg 13 (by decide)) (last.down (by omega)) key ptr keyIn
    have e₂ := Eval.binary .add (m:=a) r₁₁ r₁₁ r₃ (last.down (j:=b+1) (by omega)).data
      (by simp [Bin.apply,a,write,show 11 ≠ b by omega,show 3 ≠ b by omega,ptr,one])
    have e₃ := Eval.store (m:=c) r₁₁ (reg 14 (by decide)) (last.down (j:=b+1) (by omega))
      data (write_same ..) (by simp [c,a,write,show 14 ≠ b by omega,value])
    have low (j : Nat) (hj : j ≤ 15) (ne : j ≠ 11) : e j = m j := by
      simp [e,d,c,a,write,ne,show j ≠ b by omega,show j ≠ b+1 by omega]
    have e₄ := Eval.binary .add (m:=d) r₁₁ r₁₁ r₃ last.data
      (by simp [Bin.apply,d,c,a,write,show 11 ≠ b+1 by omega,show 3 ≠ b+1 by omega,
        show 3 ≠ b by omega,one] <;> omega)
    have take : Eval H W (.branch 15 2 appendPair .skip) m e 6 :=
      .thenPos r₁₅ yes (e₁.seq (e₂.seq (e₃.seq e₄))) (reg 2 (by decide))
        (Int.le_of_eq ((low 2 (by decide) (by decide)).trans zero))
    have sub := dec ((low 12 (by decide) (by decide)).trans rem)
      ((low 3 (by decide) (by decide)).trans one)
    refine ⟨_,7,by simp [yes],take.seq sub,by simp [e,write,yes],write_same ..,?_,?_⟩
    · intro _
      simp [e,d,c,a,write,show b ≠ 11 by omega,show b ≠ 12 by omega,
        show b+1 ≠ 11 by omega,show b+1 ≠ 12 by omega]
    · intro j h₁ h₂ safe
      simp [e,d,c,a,write,h₁,h₂,(safe yes).1,(safe yes).2]
  · have skip : Eval H W (.branch 15 2 appendPair .skip) m m 1 :=
      .elseNonpos r₁₅ (Int.le_of_not_gt yes) (.skip _)
    exact ⟨_,2,by simp [yes],skip.seq (dec rem one),by simp [write,yes,ptr],write_same ..,
      fun h => False.elim (yes h),fun _ _ h _ => write_other h ..⟩

end MSSC.RAM.Flow.OrderK
