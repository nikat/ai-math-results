import MSSC.FlowStep

/-! Read the three fields of a slice and initialize the scan. The
output cursor skips three cells reserved for the computed header. -/
namespace MSSC.RAM.Flow.ShapeK

variable {H W a b r q h : Nat} {m : Mem}

private def header : Cmd :=
  .seq (.op (.load 20 21))
  (.seq (.op (.add 21 21 3))
  (.seq (.op (.load 23 21))
  (.seq (.op (.add 21 21 3))
  (.seq (.op (.load 27 21))
        (.op (.add 21 21 3))))))

private theorem header_eval (one : m 3 = 1) (src : m 21 = a)
    (len : m a = r) (quota : m (a+1) = q) (test : m (a+2) = h)
    (lo : 80 ≤ a) (last : Addr H W (a+3))
    (dr : Addr H W r) (dq : Addr H W q) (dh : Addr H W h) :
    ∃ t, Eval H W header m t 6 ∧ t 20 = r ∧ t 23 = q ∧ t 27 = h ∧ t 21 = ↑(a+3 : Nat) ∧
      (∀ j, j ≠ 20 → j ≠ 21 → j ≠ 23 → j ≠ 27 → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 27) : Addr H W j := last.down (by omega)
  have r₂₁ := reg 21 (by decide)
  have r₃ := reg 3 (by decide)
  have aq := last.down (j:=a+1) (by omega)
  have ah := last.down (j:=a+2) (by omega)
  let u := write m 20 r
  let v := write u 21 (a+1 : Nat)
  let w := write v 23 q
  let x := write w 21 (a+2 : Nat)
  let y := write x 27 h
  have e₁ := Eval.load (reg 20 (by decide)) r₂₁ (last.down (by omega)) dr.data src len
  have e₂ := Eval.binary .add (m:=u) r₂₁ r₂₁ r₃ aq.data
    (by simp [Bin.apply,u,write,src,one])
  have e₃ := Eval.load (m:=v) (reg 23 (by decide)) r₂₁ aq dq.data (write_same ..)
    (by simp [v,u,write,show a+1 ≠ 21 by omega,show a+1 ≠ 20 by omega,quota])
  have e₄ := Eval.binary .add (m:=w) r₂₁ r₂₁ r₃ ah.data
    (by simp [Bin.apply,w,v,u,write,one] <;> omega)
  have e₅ := Eval.load (m:=x) (reg 27 (by decide)) r₂₁ ah dh.data (write_same ..)
    (by simp [x,w,v,u,write,show a+2 ≠ 21 by omega,show a+2 ≠ 23 by omega,
      show a+2 ≠ 20 by omega,test])
  have e₆ := Eval.binary .add (m:=y) r₂₁ r₂₁ r₃ last.data
    (by simp [Bin.apply,y,x,w,v,u,write,one] <;> omega)
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq e₆)))),?_,?_,?_,write_same ..,?_⟩
  · simp [y,x,w,v,u,write]
  · simp [y,x,w,write]
  · simp [y,write]
  · intro j h₁ h₂ h₃ h₄
    simp [y,x,w,v,u,write,h₁,h₂,h₃,h₄]

def start : Cmd :=
  .seq header
  (.seq (.op (.literal 17 3))
  (.seq (.op (.add 17 25 17))
  (.seq (.op (.add 18 2 2))
        (.op (.add 19 2 2)))))

theorem start_eval (zero : m 2 = 0) (one : m 3 = 1) (src : m 21 = a) (dst : m 25 = b)
    (len : m a = r) (quota : m (a+1) = q) (test : m (a+2) = h)
    (lo : 80 ≤ a) (hi : 80 ≤ b) (last : Addr H W (a+3)) (far : Addr H W (b+3))
    (dr : Addr H W r) (dq : Addr H W q) (dh : Addr H W h) :
    ∃ t, Eval H W start m t 10 ∧ t 20 = r ∧ t 23 = q ∧ t 27 = h ∧
      t 21 = ↑(a+3 : Nat) ∧ t 17 = ↑(b+3 : Nat) ∧ t 18 = 0 ∧ t 19 = 0 ∧
      (∀ j, j < 11 ∨ 21 < j → j ≠ 23 → j ≠ 27 → t j = m j) := by
  obtain ⟨s,ev,width,count,check,next,save⟩ :=
    header_eval one src len quota test lo last dr dq dh
  have reg (j : Nat) (hj : j ≤ 25) : Addr H W j := far.down (by omega)
  have r₁₇ := reg 17 (by decide)
  have r₂ := reg 2 (by decide)
  have z := (save 2 (by decide) (by decide) (by decide) (by decide)).trans zero
  have ptr := (save 25 (by decide) (by decide) (by decide) (by decide)).trans dst
  let u := write s 17 3
  let v := write u 17 (b+3 : Nat)
  let w := write v 18 0
  have e₁ : Eval H W (.op (.literal 17 3)) s u 1 :=
    .op (.literal r₁₇ (reg 3 (by decide)).data)
  have e₂ := Eval.binary .add (m:=u) r₁₇ (reg 25 (by decide)) r₁₇ far.data
    (by simp [Bin.apply,u,write,ptr])
  have e₃ := Eval.binary .add (m:=v) (reg 18 (by decide)) r₂ r₂ (reg 0 (by decide)).data
    (by simp [Bin.apply,v,u,write,z])
  have e₄ := Eval.binary .add (m:=w) (reg 19 (by decide)) r₂ r₂ (reg 0 (by decide)).data
    (by simp [Bin.apply,w,v,u,write,z])
  refine ⟨_,ev.seq (e₁.seq (e₂.seq (e₃.seq e₄))),?_,?_,?_,?_,?_,?_,write_same ..,?_⟩
  · simp [w,v,u,write,width]
  · simp [w,v,u,write,count]
  · simp [w,v,u,write,check]
  · simp [w,v,u,write,next]
  · simp [w,v,write]
  · simp [w,write]
  · intro j hj h₁ h₂
    simp [w,v,u,write,show j ≠ 17 by omega,show j ≠ 18 by omega,show j ≠ 19 by omega]
    exact save j (by omega) (by omega) h₁ h₂

end MSSC.RAM.Flow.ShapeK
