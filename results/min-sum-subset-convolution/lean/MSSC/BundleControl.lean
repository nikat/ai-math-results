import MSSC.BundlePart

/-! The bundle scan reads the length at the base address, advances one
cell per split and accumulates the two reader outputs separately. -/
namespace MSSC.RAM.Flow.BundleK

variable {H W d a N x y A B : Nat} {m : Mem}

def start : Cmd :=
  .seq (.op (.load 66 49))
  (.seq (.op (.add 64 49 2))
  (.seq (.op (.add 65 49 3))
  (.seq (.op (.add 67 2 2))
        (.op (.add 68 2 2)))))

theorem start_eval (zero : m 2 = 0) (one : m 3 = 1) (base : m 49 = d)
    (len : m d = N) (regs : Addr H W 79) (next : Addr H W (d+1)) (fit : Data W (N : Int)) :
    ∃ t, Eval H W start m t 5 ∧ t 64 = d ∧ t 65 = ↑(d+1 : Nat) ∧ t 66 = N ∧
      t 67 = 0 ∧ t 68 = 0 ∧ (∀ j, j < 64 ∨ 68 < j → t j = m j) := by
  have r₂ := regs.down (j:=2) (by decide)
  have r₄₉ := regs.down (j:=49) (by decide)
  have here := next.down (j:=d) (by omega)
  have dz : Data W 0 := (regs.down (j:=0) (by decide)).data
  let u := write m 66 N
  let v := write u 64 d
  let w := write v 65 (d+1 : Nat)
  let z := write w 67 0
  have e₁ := Eval.load (regs.down (j:=66) (by decide)) r₄₉ here fit base len
  have e₂ := Eval.binary .add (m:=u) (regs.down (j:=64) (by decide)) r₄₉ r₂ here.data
    (by simp [Bin.apply,u,write,base,zero])
  have e₃ := Eval.binary .add (m:=v) (regs.down (j:=65) (by decide)) r₄₉
    (regs.down (j:=3) (by decide)) next.data (by simp [Bin.apply,v,u,write,base,one])
  have e₄ := Eval.binary .add (m:=w) (regs.down (j:=67) (by decide)) r₂ r₂ dz
    (by simp [Bin.apply,w,v,u,write,zero])
  have e₅ := Eval.binary .add (m:=z) (regs.down (j:=68) (by decide)) r₂ r₂ dz
    (by simp [Bin.apply,z,w,v,u,write,zero])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅))),?_,?_,?_,?_,write_same ..,?_⟩
  · simp [z,w,v,write]
  · simp [z,w,write]
  · simp [z,w,v,u,write]
  · simp [z,write]
  · intro j hj
    simp [z,w,v,u,write,show j ≠ 64 by omega,show j ≠ 65 by omega,show j ≠ 66 by omega,
      show j ≠ 67 by omega,show j ≠ 68 by omega]

def accumulate : Cmd :=
  .seq (.op (.add 65 65 3))
  (.seq (.op (.sub 66 66 3))
  (.seq (.op (.add 67 67 27))
        (.op (.add 68 68 55))))

theorem accumulate_eval (_zero : m 2 = 0) (one : m 3 = 1) (left : m 27 = x)
    (right : m 55 = y) (ptr : m 65 = a) (rem : m 66 = ↑(N+1 : Nat))
    (first : m 67 = A) (second : m 68 = B) (regs : Addr H W 79)
    (next : Addr H W (a+1)) (fit : Data W (N : Int))
    (da : Data W ↑(A+x : Nat)) (db : Data W ↑(B+y : Nat)) :
    ∃ t, Eval H W accumulate m t 4 ∧ t 65 = ↑(a+1 : Nat) ∧ t 66 = N ∧
      t 67 = ↑(A+x : Nat) ∧ t 68 = ↑(B+y : Nat) ∧
      (∀ j, j < 65 ∨ 68 < j → t j = m j) := by
  have r₃ := regs.down (j:=3) (by decide)
  have r₆₅ := regs.down (j:=65) (by decide)
  have r₆₆ := regs.down (j:=66) (by decide)
  have r₆₇ := regs.down (j:=67) (by decide)
  have r₆₈ := regs.down (j:=68) (by decide)
  let u := write m 65 (a+1 : Nat)
  let v := write u 66 N
  let w := write v 67 (A+x : Nat)
  have e₁ := Eval.binary .add (m:=m) r₆₅ r₆₅ r₃ next.data (by simp [Bin.apply,ptr,one])
  have e₂ := Eval.binary .sub (m:=u) r₆₆ r₆₆ r₃ fit (by simp [Bin.apply,u,write,rem,one])
  have e₃ := Eval.binary .add (m:=v) r₆₇ r₆₇ (regs.down (j:=27) (by decide)) da
    (by simp [Bin.apply,v,u,write,first,left])
  have e₄ := Eval.binary .add (m:=w) r₆₈ r₆₈ (regs.down (j:=55) (by decide)) db
    (by simp [Bin.apply,w,v,u,write,second,right])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq e₄)),?_,?_,?_,write_same ..,?_⟩
  · simp [w,v,u,write]
  · simp [w,v,write]
  · simp [w,write]
  · intro j hj
    simp [w,v,u,write,show j ≠ 65 by omega,show j ≠ 66 by omega,
      show j ≠ 67 by omega,show j ≠ 68 by omega]

def finish : Cmd :=
  .seq (.op (.add 49 64 2))
  (.seq (.op (.add 27 67 2))
        (.op (.add 55 68 2)))

theorem finish_eval (zero : m 2 = 0) (_one : m 3 = 1) (base : m 64 = d)
    (first : m 67 = A) (second : m 68 = B) (regs : Addr H W 79)
    (addr : Addr H W d) (da : Data W (A : Int)) (db : Data W (B : Int)) :
    ∃ t, Eval H W finish m t 3 ∧ t 49 = d ∧ t 27 = A ∧ t 55 = B ∧
      (∀ j, j ≠ 49 → j ≠ 27 → j ≠ 55 → t j = m j) := by
  have r₂ := regs.down (j:=2) (by decide)
  let u := write m 49 d
  let v := write u 27 A
  have e₁ := Eval.binary .add (m:=m) (regs.down (j:=49) (by decide))
    (regs.down (j:=64) (by decide)) r₂ addr.data (by simp [Bin.apply,base,zero])
  have e₂ := Eval.binary .add (m:=u) (regs.down (j:=27) (by decide))
    (regs.down (j:=67) (by decide)) r₂ da (by simp [Bin.apply,u,write,first,zero])
  have e₃ := Eval.binary .add (m:=v) (regs.down (j:=55) (by decide))
    (regs.down (j:=68) (by decide)) r₂ db (by simp [Bin.apply,v,u,write,second,zero])
  refine ⟨_,e₁.seq (e₂.seq e₃),?_,?_,write_same ..,?_⟩
  · simp [v,u,write]
  · simp [v,write]
  · intro j h₁ h₂ h₃
    simp [v,u,write,h₁,h₂,h₃]

end MSSC.RAM.Flow.BundleK
