import MSSC.FlowStep

/-! Keep the first description's data across construction of the
second. Copy the active base and count before reusing their registers. -/
namespace MSSC.RAM.Flow.ShapeK

variable {H W A B C L R b c d : Nat} {m : Mem}

def cache : Cmd :=
  .seq (.op (.add 44 6 2))
  (.seq (.op (.add 45 5 2)) (.op (.add 48 26 2)))

theorem cache_eval (z : m 2 = 0) (fst : m 6 = A) (snd : m 5 = B) (len : m 26 = L)
    (regs : Addr H W 79) (hA : Addr H W A) (hB : Addr H W B) (hL : Addr H W L) :
    ∃ t, Eval H W cache m t 3 ∧ t 44 = A ∧ t 45 = B ∧ t 48 = L ∧
      (∀ j, j ≠ 44 → j ≠ 45 → j ≠ 48 → t j = m j) := by
  let t₁ := write m 44 A
  let t₂ := write t₁ 45 B
  have r₂ := regs.down (j:=2) (by decide)
  have e₁ := Eval.binary .add (m:=m) (regs.down (j:=44) (by decide))
    (regs.down (j:=6) (by decide)) r₂ hA.data (by simp [Bin.apply,z,fst])
  have e₂ := Eval.binary .add (m:=t₁) (regs.down (j:=45) (by decide))
    (regs.down (j:=5) (by decide)) r₂ hB.data (by simp [Bin.apply,t₁,write,z,snd])
  have e₃ := Eval.binary .add (m:=t₂) (regs.down (j:=48) (by decide))
    (regs.down (j:=26) (by decide)) r₂ hL.data (by simp [Bin.apply,t₂,t₁,write,z,len])
  refine ⟨_,e₁.seq (e₂.seq e₃),?_,?_,write_same ..,?_⟩
  · simp [t₂,t₁,write]
  · simp [t₂,write]
  · intro j h₄₄ h₄₅ h₄₈
    simp [t₂,t₁,write,h₄₄,h₄₅,h₄₈]

def restore : Cmd :=
  .seq (.op (.add 6 5 2))
  (.seq (.op (.add 31 26 2))
  (.seq (.op (.add 4 44 2))
  (.seq (.op (.add 5 45 2))
  (.seq (.op (.add 7 44 2))
  (.seq (.op (.add 23 30 2))
  (.seq (.op (.add 25 47 2))
  (.seq (.op (.add 26 48 2)) (.op (.add 29 34 2)))))))))

theorem restore_eval (z : m 2 = 0) (fst : m 44 = A) (snd : m 45 = B) (left : m 47 = b)
    (len : m 48 = L) (base : m 5 = C) (num : m 26 = R) (right : m 34 = c)
    (dst : m 30 = d) (regs : Addr H W 79) (hA : Addr H W A) (hB : Addr H W B)
    (hb : Addr H W b) (hL : Addr H W L) (hC : Addr H W C) (hR : Addr H W R)
    (hc : Addr H W c) (hd : Addr H W d) :
    ∃ t, Eval H W restore m t 9 ∧ t 4 = A ∧ t 5 = B ∧ t 6 = C ∧ t 7 = A ∧
      t 23 = d ∧ t 25 = b ∧ t 26 = L ∧ t 29 = c ∧ t 31 = R ∧
      (∀ j, j ≠ 4 → j ≠ 5 → j ≠ 6 → j ≠ 7 → j ≠ 23 → j ≠ 25 → j ≠ 26 →
        j ≠ 29 → j ≠ 31 → t j = m j) := by
  let t₁ := write m 6 C
  let t₂ := write t₁ 31 R
  let t₃ := write t₂ 4 A
  let t₄ := write t₃ 5 B
  let t₅ := write t₄ 7 A
  let t₆ := write t₅ 23 d
  let t₇ := write t₆ 25 b
  let t₈ := write t₇ 26 L
  have r₂ := regs.down (j:=2) (by decide)
  have r₄₄ := regs.down (j:=44) (by decide)
  have e₁ := Eval.binary .add (m:=m) (regs.down (j:=6) (by decide))
    (regs.down (j:=5) (by decide)) r₂ hC.data (by simp [Bin.apply,base,z])
  have e₂ := Eval.binary .add (m:=t₁) (regs.down (j:=31) (by decide))
    (regs.down (j:=26) (by decide)) r₂ hR.data (by simp [Bin.apply,t₁,write,num,z])
  have e₃ := Eval.binary .add (m:=t₂) (regs.down (j:=4) (by decide))
    r₄₄ r₂ hA.data (by simp [Bin.apply,t₂,t₁,write,fst,z])
  have e₄ := Eval.binary .add (m:=t₃) (regs.down (j:=5) (by decide))
    (regs.down (j:=45) (by decide)) r₂ hB.data (by simp [Bin.apply,t₃,t₂,t₁,write,snd,z])
  have e₅ := Eval.binary .add (m:=t₄) (regs.down (j:=7) (by decide))
    r₄₄ r₂ hA.data (by simp [Bin.apply,t₄,t₃,t₂,t₁,write,fst,z])
  have e₆ := Eval.binary .add (m:=t₅) (regs.down (j:=23) (by decide))
    (regs.down (j:=30) (by decide)) r₂ hd.data
    (by simp [Bin.apply,t₅,t₄,t₃,t₂,t₁,write,dst,z])
  have e₇ := Eval.binary .add (m:=t₆) (regs.down (j:=25) (by decide))
    (regs.down (j:=47) (by decide)) r₂ hb.data
    (by simp [Bin.apply,t₆,t₅,t₄,t₃,t₂,t₁,write,left,z])
  have e₈ := Eval.binary .add (m:=t₇) (regs.down (j:=26) (by decide))
    (regs.down (j:=48) (by decide)) r₂ hL.data
    (by simp [Bin.apply,t₇,t₆,t₅,t₄,t₃,t₂,t₁,write,len,z])
  have e₉ := Eval.binary .add (m:=t₈) (regs.down (j:=29) (by decide))
    (regs.down (j:=34) (by decide)) r₂ hc.data
    (by simp [Bin.apply,t₈,t₇,t₆,t₅,t₄,t₃,t₂,t₁,write,right,z])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq (e₈.seq e₉))))))),
    ?_,?_,?_,?_,?_,?_,?_,write_same ..,?_,?_⟩
  · simp [t₈,t₇,t₆,t₅,t₄,t₃,write]
  · simp [t₈,t₇,t₆,t₅,t₄,write]
  · simp [t₈,t₇,t₆,t₅,t₄,t₃,t₂,t₁,write]
  · simp [t₈,t₇,t₆,t₅,write]
  · simp [t₈,t₇,t₆,write]
  · simp [t₈,t₇,write]
  · simp [t₈,write]
  · simp [t₈,t₇,t₆,t₅,t₄,t₃,t₂,write]
  · intro j h₄ h₅ h₆ h₇ h₂₃ h₂₅ h₂₆ h₂₉ h₃₁
    simp [t₈,t₇,t₆,t₅,t₄,t₃,t₂,t₁,write,h₄,h₅,h₆,h₇,h₂₃,h₂₅,h₂₆,h₂₉,h₃₁]

end MSSC.RAM.Flow.ShapeK
