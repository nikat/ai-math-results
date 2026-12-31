import MSSC.OrderState

/-! Both passes restart the input cursor. The second pass resumes
the output cursor where the first pass left it. -/
namespace MSSC.RAM.Flow.OrderK

def route (v : Nat) : Cmd :=
  .seq (.op (.literal 6 v))
  (.seq (.op (.add 10 20 2))
  (.seq (.op (.add 12 22 2))
    (if v = 0 then .op (.add 11 21 2) else .skip)))

theorem route_eval {H W D a b N v : Nat} {m : Mem}
    (z : m 2 = 0) (o : m 3 = 1) (two : m 4 = 2) (divisor : m 5 = D)
    (src : m 20 = a) (dst : (if v = 0 then m 21 else m 11) = b)
    (size : m 22 = N) (small : v ≤ 1) (regs : Addr H W 23)
    (ha : Addr H W a) (hb : Addr H W b) (hn : Addr H W N) :
    ∃ t, Eval H W (route v) m t (if v = 0 then 4 else 3) ∧ Control t D v a b N ∧
      (∀ j, j ≠ 6 → j < 10 ∨ 19 < j → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 23) : Addr H W j := regs.down hj
  have r₂ := reg 2 (by decide)
  let x := write m 6 v
  let y := write x 10 a
  let u := write y 12 N
  have e₁ : Eval H W (.op (.literal 6 v)) m x 1 :=
    .op (.literal (reg 6 (by decide)) (reg v (by omega)).data)
  have e₂ := Eval.binary .add (m:=x) (reg 10 (by decide)) (reg 20 (by decide)) r₂
    ha.data (by simp [Bin.apply,x,write,src,z])
  have e₃ := Eval.binary .add (m:=y) (reg 12 (by decide)) (reg 22 (by decide)) r₂
    hn.data (by simp [Bin.apply,y,x,write,size,z])
  have same (j : Nat) (ne : j ≠ 6) (hj : j < 10 ∨ 19 < j) : u j = m j := by
    simp [u,y,x,write,ne,show j ≠ 10 by omega,show j ≠ 12 by omega]
  by_cases h : v = 0
  · rw [ite_eq_left h] at dst
    have e₄ := Eval.binary .add (m:=u) (reg 11 (by decide)) (reg 21 (by decide)) r₂
      hb.data (by simp [Bin.apply,u,y,x,write,dst,z])
    rw [route,ite_eq_left h,ite_eq_left h]
    refine ⟨_,e₁.seq (e₂.seq (e₃.seq e₄)),?_,?_⟩
    · constructor <;> simp [u,y,x,write,z,o,two,divisor]
    · intro j ne hj
      exact (write_other (by omega) _ _).trans (same j ne hj)
  · rw [ite_eq_right h] at dst
    rw [route,ite_eq_right h,ite_eq_right h]
    refine ⟨u,e₁.seq (e₂.seq (e₃.seq (.skip _))),?_,same⟩
    constructor <;> simp [u,y,x,write,z,o,two,divisor,dst]

end MSSC.RAM.Flow.OrderK
