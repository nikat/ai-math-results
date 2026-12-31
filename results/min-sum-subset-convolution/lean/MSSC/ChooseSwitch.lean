import MSSC.FlowStep

/-! Save each output interval before the label scan. The second scan
takes the next pair of base offsets and its own quota table. -/
namespace MSSC.RAM.Flow.QuotaK

variable {H W A B a b N : Nat} {m : Mem}

private def mark (p : Nat) : Cmd :=
  .seq (.op (.add (p+1) 24 2)) (.op (.add p 23 2))

def markLeft := mark 44

def markRight := mark 47

private theorem mark_eval {p : Nat} (lo : 44 ≤ p) (hi : p ≤ 47)
    (ptr : m 23 = b) (len : m 24 = N) (zero : m 2 = 0)
    (regs : Addr H W 79) (hb : Addr H W b) (hn : Addr H W N) :
    ∃ t, Eval H W (mark p) m t 2 ∧ t p = b ∧ t (p+1) = N ∧
      (∀ j, j ≠ p → j ≠ p+1 → t j = m j) := by
  have r₂ := regs.down (j:=2) (by decide)
  let u := write m (p+1) N
  have e₁ := Eval.binary .add (m:=m) (regs.down (j:=p+1) (by omega))
    (regs.down (j:=24) (by decide)) r₂ hn.data (by simp [Bin.apply,len,zero])
  have e₂ := Eval.binary .add (m:=u) (regs.down (j:=p) (by omega))
    (regs.down (j:=23) (by decide)) r₂ hb.data
    (by simp [Bin.apply,u,write,show 23 ≠ p+1 by omega,show 2 ≠ p+1 by omega,ptr,zero])
  refine ⟨_,e₁.seq e₂,write_same ..,?_,?_⟩
  · simp [u,write]
  · intro j h₁ h₂
    simp [u,write,h₁,h₂]

theorem markLeft_eval (ptr : m 23 = b) (len : m 24 = N) (zero : m 2 = 0)
    (regs : Addr H W 79) (hb : Addr H W b) (hn : Addr H W N) :
    ∃ t, Eval H W markLeft m t 2 ∧ t 44 = b ∧ t 45 = N ∧
      (∀ j, j ≠ 44 → j ≠ 45 → t j = m j) :=
  mark_eval (p:=44) (by decide) (by decide) ptr len zero regs hb hn

theorem markRight_eval (ptr : m 23 = b) (len : m 24 = N) (zero : m 2 = 0)
    (regs : Addr H W 79) (hb : Addr H W b) (hn : Addr H W N) :
    ∃ t, Eval H W markRight m t 2 ∧ t 47 = b ∧ t 48 = N ∧
      (∀ j, j ≠ 47 → j ≠ 48 → t j = m j) :=
  mark_eval (p:=47) (by decide) (by decide) ptr len zero regs hb hn

def switch : Cmd :=
  .seq (.op (.add 4 6 2))
  (.seq (.op (.add 5 7 2))
  (.seq (.op (.add 25 29 2))
        (.op (.add 26 31 2))))

theorem switch_eval (fst : m 6 = A) (snd : m 7 = B) (ptr : m 29 = a)
    (len : m 31 = N) (zero : m 2 = 0) (regs : Addr H W 79)
    (da : Data W (A : Int)) (db : Data W (B : Int)) (ha : Addr H W a) (hn : Addr H W N) :
    ∃ t, Eval H W switch m t 4 ∧ t 4 = A ∧ t 5 = B ∧ t 25 = a ∧ t 26 = N ∧
      (∀ j, j ≠ 4 → j ≠ 5 → j ≠ 25 → j ≠ 26 → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 79) : Addr H W j := regs.down hj
  have r₂ := reg 2 (by decide)
  let u := write m 4 A
  let v := write u 5 B
  let s := write v 25 a
  have e₁ := Eval.binary .add (m:=m) (reg 4 (by decide)) (reg 6 (by decide)) r₂ da
    (by simp [Bin.apply,fst,zero])
  have e₂ := Eval.binary .add (m:=u) (reg 5 (by decide)) (reg 7 (by decide)) r₂ db
    (by simp [Bin.apply,u,write,snd,zero])
  have e₃ := Eval.binary .add (m:=v) (reg 25 (by decide)) (reg 29 (by decide)) r₂ ha.data
    (by simp [Bin.apply,v,u,write,ptr,zero])
  have e₄ := Eval.binary .add (m:=s) (reg 26 (by decide)) (reg 31 (by decide)) r₂ hn.data
    (by simp [Bin.apply,s,v,u,write,len,zero])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq e₄)),?_,?_,?_,write_same ..,?_⟩
  · simp [s,v,u,write]
  · simp [s,v,write]
  · simp [s,write]
  · intro j h₁ h₂ h₃ h₄
    simp [s,v,u,write,h₁,h₂,h₃,h₄]

end MSSC.RAM.Flow.QuotaK
