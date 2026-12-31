import MSSC.BankCore

/-! Keep the count of remaining batches immediately below the seven
spill slots. Each decrement refreshes the loop test in register 12. -/
namespace MSSC.RAM.Flow.SweepK

variable {x r H W : Nat} {m : Mem}

def peek : Cmd :=
  .seq (.op (.literal 11 8)) (.seq (.op (.sub 11 49 11)) (.op (.load 12 11)))

def tick : Cmd :=
  .seq peek (.seq (.op (.sub 12 12 3)) (.op (.store 11 12)))

private theorem peek_at (ptr : m 49 = x) (lo : 88 ≤ x) (last : Addr H W x)
    (rem : m (x-8) = r) (fit : Data W (r : Int)) :
    ∃ t, Eval H W peek m t 3 ∧ t 11 = ↑(x-8 : Nat) ∧ t 12 = r ∧
      (∀ j, j ≠ 11 → j ≠ 12 → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 49) : Addr H W j := last.down (by omega)
  have a := last.down (j:=x-8) (by omega)
  have cur := reg 11 (by decide)
  let u := write m 11 8
  let v := write u 11 (x-8 : Nat)
  have e₁ : Eval H W (.op (.literal 11 8)) m u 1 :=
    .op (.literal cur (reg 8 (by decide)).data)
  have e₂ := Eval.binary .sub (m:=u) cur (reg 49 (by decide)) cur a.data
    (by simp [u,write,Bin.apply,ptr]; omega)
  have e₃ := Eval.load (m:=v) (reg 12 (by decide)) cur a fit (write_same ..)
    (by simp [v,u,write,show x-8 ≠ 11 by omega,rem])
  refine ⟨_,e₁.seq (e₂.seq e₃),?_,write_same ..,?_⟩
  · simp [write,v]
  · intro j ne neq
    simp [v,u,write,ne,neq]

theorem peek_eval (ptr : m 49 = x) (lo : 88 ≤ x) (last : Addr H W x)
    (rem : m (x-8) = r) (fit : Data W (r : Int)) :
    ∃ t, Eval H W peek m t 3 ∧ t 12 = r ∧
      (∀ j, j ≠ 11 → j ≠ 12 → t j = m j) := by
  obtain ⟨t,ev,_,count,keep⟩ := peek_at ptr lo last rem fit
  exact ⟨t,ev,count,keep⟩

theorem tick_eval (ptr : m 49 = x) (lo : 88 ≤ x) (last : Addr H W x)
    (rem : m (x-8) = ↑(r+1 : Nat)) (one : m 3 = 1) (fit : Data W ↑(r+1 : Nat)) :
    ∃ t, Eval H W tick m t 5 ∧ t 12 = r ∧ t (x-8) = r ∧
      (∀ j, j ≠ 11 → j ≠ 12 → j ≠ x-8 → t j = m j) := by
  obtain ⟨v,ev,addr,count,keep⟩ := peek_at ptr lo last rem fit
  have dr : Data W (r : Int) :=
    (Addr.down (H:=r+1+1) (i:=r+1) ⟨Nat.le_refl _,fit⟩ (Nat.le_succ r)).data
  have reg := last.down (j:=12) (by omega)
  have sub := Eval.binary .sub (m:=v) reg reg (last.down (j:=3) (by omega)) dr
    (by simp [Bin.apply,count,keep 3 (by decide) (by decide),one])
  have put := Eval.store (m:=write v 12 r) (last.down (j:=11) (by omega)) reg
    (last.down (j:=x-8) (by omega)) dr (by simp [write,addr]) (write_same ..)
  refine ⟨_,ev.seq (sub.seq put),?_,write_same ..,?_⟩
  · simp [write,show 12 ≠ x-8 by omega]
  · intro j ne neq miss
    simp [write,miss,neq,keep j ne neq]

end MSSC.RAM.Flow.SweepK
